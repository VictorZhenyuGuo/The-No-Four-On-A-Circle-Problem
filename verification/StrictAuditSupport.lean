import Lean.Elab.Command
import Lean.Replay
import Lean.Util.FoldConsts
import KernelReplaySupport

open Lean Elab Command

namespace IndependentStrictAudit

/-- Lean 4.26's Replay routine submits `quotDecl` separately for every primitive
quotient constant. Submit that kernel command once, then compare all generated
quotient primitives against their saved signatures/kinds. All other work uses
the official replay routines unchanged. -/
def checkedReplay (constants : Std.HashMap Name ConstantInfo)
    (blank : Environment) : IO Environment := do
  let mut remaining : NameSet := {}
  for (name, info) in constants.toList do
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"Replay refuses unsafe/partial constant {name}"
    match info with
    | .quotInfo q =>
      match q.kind with
      | .type => remaining := remaining.insert name
      | _ => pure ()
    | _ => remaining := remaining.insert name
  let (_, state) ← StateRefT'.run (s := { env := blank, remaining : IndependentReplay.Replay.State }) do
    ReaderT.run (r := {newConstants := constants : IndependentReplay.Replay.Context}) do
      if constants.contains ``Quot then
        IndependentReplay.Replay.replayConstant ``Eq
        IndependentReplay.Replay.replayConstant ``Quot
      for name in remaining do IndependentReplay.Replay.replayConstant name
      IndependentReplay.Replay.checkPostponedConstructors
      IndependentReplay.Replay.checkPostponedRecursors
  let kind : QuotKind → Nat := fun k => match k with
    | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
  for (name, info) in constants.toList do
    if let .quotInfo original := info then
      let some (.quotInfo generated) := state.env.checked.get.find? name |
        throw <| IO.userError s!"Missing regenerated quotient primitive {name}"
      unless original.name == generated.name && original.levelParams == generated.levelParams &&
          original.type == generated.type && kind original.kind == kind generated.kind do
        throw <| IO.userError s!"Regenerated quotient primitive differs: {name}"
  return state.env

structure AuditState where
  visited : NameSet := {}
  constants : Std.HashMap Name ConstantInfo := {}
  axioms : Array Name := #[]
  unsafeOrPartial : Array Name := #[]

abbrev AuditM := ReaderT Environment <| StateT AuditState (Except String)

/-- Every reachable constant must exist in the checked kernel environment.
Types, proof/definition bodies, opaque bodies, and whole inductive blocks are
included. Unlike CollectAxioms, a missing constant is an error. -/
partial def visit (name : Name) : AuditM Unit := do
  unless (← get).visited.contains name do
    let env ← read
    let some info := env.checked.get.find? name |
      throw s!"Reachable constant absent from checked kernel environment: {name}"
    modify fun s => {s with
      visited := s.visited.insert name
      constants := s.constants.insert name info}
    if info.isUnsafe || info.isPartial then
      modify fun s => {s with unsafeOrPartial := s.unsafeOrPartial.push name}
    info.type.getUsedConstants.forM visit
    match info with
    | .axiomInfo _ => modify fun s => {s with axioms := s.axioms.push name}
    | .defnInfo v => v.value.getUsedConstants.forM visit
    | .thmInfo v => v.value.getUsedConstants.forM visit
    | .opaqueInfo v => v.value.getUsedConstants.forM visit
    | .inductInfo v => v.all.forM visit *> v.ctors.forM visit
    | .recInfo v => v.all.forM visit
    | .ctorInfo v => visit v.induct
    | .quotInfo _ => pure ()

/-- Check exact originating modules, including private and unused declarations.
Optionally replay the complete safe mathematical closure into an empty kernel. -/
def check (modules : Array Name) (replay : Bool) : CommandElabM Unit := do
  let expected := modules.foldl (fun (s : NameSet) n => s.insert n) {}
  let env ← getEnv
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Expected module not imported: {m}"
  let mut roots : Array Name := #[]
  let mut logicalRoots : Array Name := #[]
  let mut generatedUnsafeRoots : Array Name := #[]
  let mut theorems := 0
  let mut safeTheorems := 0
  let mut privateNames := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if expected.contains env.header.moduleNames[idx.toNat]! then
        unless (env.checked.get.find? name).isSome do
          throwError "Project root absent from checked environment: {name}"
        match info with
        | .axiomInfo _ => throwError "Project-local axiom rejected: {name}"
        | .thmInfo _ =>
          theorems := theorems + 1
          if info.isUnsafe || info.isPartial then
            throwError "A theorem is classified unsafe/partial: {name}"
          safeTheorems := safeTheorems + 1
        | _ => pure ()
        if (toString name).startsWith "_private." then
          privateNames := privateNames + 1
        roots := roots.push name
        if info.isUnsafe || info.isPartial then
          unless (toString name).endsWith "._unsafe_rec" do
            throwError "Unexpected unsafe/partial project declaration: {name}"
          generatedUnsafeRoots := generatedUnsafeRoots.push name
        else
          logicalRoots := logicalRoots.push name
  unless safeTheorems == theorems do
    throwError "Some project theorem is absent from the mathematical roots"
  let result := ((roots.forM visit).run env).run {}
  let (_, state) ← match result with
    | .ok result => pure result
    | .error message => throwError message
  for name in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "Unexpected transitive axiom: {name}"
  logInfo m!"ALL-DECLARATION STRICT PASS: {modules.size} exact modules; {roots.size} declarations; {theorems} theorems; {privateNames} private names; {state.constants.size} reachable constants; axioms {state.axioms}; zero missing constants"
  logInfo m!"GENERATED EXECUTION ROOTS ({generatedUnsafeRoots.size}; also axiom-scanned): {generatedUnsafeRoots}"
  let logicalResult := ((logicalRoots.forM visit).run env).run {}
  let (_, logicalState) ← match logicalResult with
    | .ok result => pure result
    | .error message => throwError message
  unless logicalState.unsafeOrPartial.isEmpty do
    throwError "Unsafe or partial constants in mathematical closure: {logicalState.unsafeOrPartial}"
  logInfo m!"STRICT PASS: {logicalRoots.size} mathematical project declarations including all {safeTheorems} theorems; {logicalState.constants.size} mathematical dependency constants; zero missing/unsafe/partial constants"
  if replay then
    let blank ← mkEmptyEnvironment 0
    unless blank.constants.toList.isEmpty do
      throwError "Kernel replay environment is not empty"
    let checked ← checkedReplay logicalState.constants blank
    for name in logicalState.visited do
      unless (checked.checked.get.find? name).isSome do
        throwError "Replay failed to reconstruct constant: {name}"
    logInfo m!"KERNEL REPLAY PASS: {logicalState.constants.size} mathematical dependency constants checked in a new empty environment at trust level 0"

end IndependentStrictAudit
