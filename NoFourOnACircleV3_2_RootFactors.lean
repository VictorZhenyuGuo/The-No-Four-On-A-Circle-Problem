import NoFourOnACircleV3_2_FactorBudget
import NoFourOnACircleV3_2_CutoffLeading
import NoFourOnACircleV3_2_ForcedCost
/-! # Root-factor coefficient accounting with compulsory old sites kept to the end -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder FirstDirections PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def altered (absorb : Bool) (x : ℚ) := if absorb then |x| else x

def rowFactors (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) (f : Bool) :=
  (m.dirs.filter (keepForced b)).map (fun d=>fullLinePoly (grid n) m.heavy d p (fun r=>altered f (m.response d p r false none)))

def leftFactors (m : Model) (n : ℕ) (e : Chord) (b : Direction) (f : Bool) :=
  mon ∅ ∅ (altered f ((2*m.G e.1)⁻¹))::recordPoly {e.1} .empty::(rowFactors m n e.1 b f++[mon ∅ ∅ 1])

def selectedRoot (m : Model) (n : ℕ) (e : Chord) (b : Direction) (f : Bool) :=
  if f then absoluteRoot m n e (keepForced b) else keptRoot m n e (keepForced b)

private theorem carry (L : List Poly) (P Q : Poly) : readEq (times P (chains L Q)) (chains L (times P Q)) := by
  induction L with
  | nil => exact fun _=>rfl
  | cons T L ih => exact read_trans (read_swap P T _) (read_mul (fun _=>rfl) ih)

theorem chain_tail (L : List Poly) (P Q : Poly) : times (chains L P) Q=chains L (times P Q) := by
  induction L with
  | nil => rfl
  | cons u L ih => change times (times u (chains L P)) Q=times u (chains L (times P Q));rw [times_assoc,ih]

private theorem selected_eq (m : Model) (n : ℕ) (e : Chord) (b : Direction) (f : Bool) (Q : Poly) :
    readEq (times (selectedRoot m n e b f) Q) (chains (leftFactors m n e b f) (times (oldPoly e.2) Q)) := by
  let denom:=mon ∅ ∅ (altered f ((2*m.G e.1)⁻¹))
  let freeze:=recordPoly {e.1} .empty
  let F:=rowFactors m n e.1 b f
  let unit:=mon ∅ ∅ 1
  let O:=oldPoly e.2
  have root : selectedRoot m n e b f=times denom (times O (times freeze (chains F unit))) := by
    cases f <;> simp [selectedRoot,absoluteRoot,keptRoot,denom,freeze,F,O,unit,chains,rowFactors,altered,absLines,lineProduct,List.foldr_map]
  rw [root,times_assoc,times_assoc,times_assoc,chain_tail]
  change readEq (times denom (times O (times freeze (chains F (times unit Q))))) (times denom (times freeze (chains (F++[unit]) (times O Q))))
  apply read_mul (fun _=>rfl)
  have p:=read_trans (read_swap O freeze _) (read_mul (fun _=>rfl) (carry F O (times unit Q)))
  apply read_trans p
  apply read_mul (fun _=>rfl)
  have plain {P Q : Poly} (hh : readEq P Q) (ys : List Poly) : readEq (chains ys P) (chains ys Q) := by
    induction ys with
    | nil => exact hh
    | cons z ys ih => exact read_mul (fun _=>rfl) ih
  simpa only [chains,List.foldr_append,List.foldr_cons,List.foldr_nil] using plain (read_swap O unit Q) F

theorem pair_factors (m : Model) (n : ℕ) (e g : Chord) (b d : Direction) (f : Bool) :
    readEq (times (selectedRoot m n e b f) (selectedRoot m n g d f))
      (chains (leftFactors m n e b f++leftFactors m n g d f) (times (oldPoly e.2) (oldPoly g.2))) := by
  let L:=leftFactors m n e b f
  let M:=leftFactors m n g d f
  let A:=oldPoly e.2
  let B:=oldPoly g.2
  have inside:=read_trans (read_comm A (selectedRoot m n g d f)) (selected_eq m n g d f A)
  have swap (ys : List Poly) {P Q : Poly} (h : readEq P Q) : readEq (chains ys P) (chains ys Q) := by
    induction ys with
    | nil => exact h
    | cons z ys ih => exact read_mul (fun _=>rfl) ih
  have eq:=read_trans (selected_eq m n e b f _) (swap L (read_trans inside (swap M (read_comm B A))))
  simpa only [L,M,A,B,chains,List.foldr_append] using eq

end
end NoFourCircle.ThirdLayer.PopulationTransfer
