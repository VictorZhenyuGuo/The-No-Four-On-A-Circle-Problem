import NoFourOnACircleV3_3_HostAverage
import NoFourOnACircleV3_2_RegularDensity
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Exact factorization of the Section 3 main term on regular marked blocks

Every special line meeting the second layer in one block has the same
first-layer mark before and after all the other blocks are adjoined.
The cut kernel is allowed to vanish. -/
namespace NoFourCircle.HostRegularDensity
open JointPattern JointPattern.Grid RootTestGeometry AxisAssignments.AllLine PaperPattern
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure Block where
  first : List GridPoint
  second : List GridPoint

def totalFirst (bs : List Block) := bs.flatMap Block.first
def totalSecond (bs : List Block) := bs.flatMap Block.second

def avoids (n : ℕ) (I Q : List GridPoint) : Prop :=
  ∀p∈Q,∀u∈I,∀e : Dir, u∉(Line.mk p e).carrier n

def separated (n : ℕ) (a b : Block) :=
  avoids n a.first b.second ∧ avoids n b.first a.second

def select (S : Finset GridPoint) : Option GridPoint :=
  if has : S.Nonempty then some has.choose else none

def factor (n : ℕ) (host : Finset GridPoint) (H : ℚ) (l : Line) (S : Finset GridPoint) :=
  match select S with
  | none=>1
  | some u=>HostKernel.kernel n host H (dir l.direction) l.root u

def frameKernel (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I : Finset GridPoint) (ls : List Line) :=
  (ls.map (fun l=>factor n host H l (l.carrier n∩I))).prod

theorem frame_scalar (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I : Finset GridPoint) (ls : List Line) :
    HostPattern.pinnedKernel n host H (splitLines n I ls).1=frameKernel n host H I ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change HostPattern.pinnedKernel n host H ((if h : (l.carrier n∩I).Nonempty then
         ((l,h.choose)::(splitLines n I ls).1,(splitLines n I ls).2)
        else ((splitLines n I ls).1,l::(splitLines n I ls).2))).1=
      factor n host H l (l.carrier n∩I)*frameKernel n host H I ls
    by_cases h : (l.carrier n∩I).Nonempty
    · simp only [h,dif_pos,HostPattern.pinnedKernel,factor,select,ih]
    · rw [dif_neg h];simp [factor,select,h,ih]

theorem product_over_lines (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I Q : List GridPoint) :
    HostAverage.kernels n host H I Q=frameKernel n host H I.toFinset (Q.flatMap rootLines) := frame_scalar n host H _ _

private theorem avoid_add (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I J Q : List GridPoint) (h : avoids n J Q) :
    frameKernel n host H (I.toFinset∪J.toFinset) (Q.flatMap rootLines)=frameKernel n host H I.toFinset (Q.flatMap rootLines) := by
  unfold frameKernel
  apply congrArg List.prod
  apply List.map_congr_left
  intro l hl
  obtain ⟨p,hp,hl⟩:=List.mem_flatMap.mp hl
  obtain ⟨e,_,rfl⟩:=List.mem_map.mp hl
  have eq : (Line.mk p e).carrier n ∩ (I.toFinset∪J.toFinset)=(Line.mk p e).carrier n ∩ I.toFinset := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,List.mem_toFinset]
    constructor
    · rintro ⟨on,yes|extra⟩
      · exact ⟨on,yes⟩
      · exact (h p hp x extra e on).elim
    · rintro ⟨on,yes⟩;exact ⟨on,Or.inl yes⟩
  rw [eq]

theorem pair_product (n : ℕ) (host : Finset GridPoint) (H : ℚ) (a b : Block) (sep : separated n a b) :
    HostAverage.kernels n host H (a.first++b.first) (a.second++b.second)=
      HostAverage.kernels n host H a.first a.second * HostAverage.kernels n host H b.first b.second := by
  simp only [product_over_lines,List.toFinset_append,List.flatMap_append]
  rw [show frameKernel n host H (a.first.toFinset∪b.first.toFinset) ((a.second.flatMap rootLines)++b.second.flatMap rootLines)=
    frameKernel n host H (a.first.toFinset∪b.first.toFinset) (a.second.flatMap rootLines)*
    frameKernel n host H (a.first.toFinset∪b.first.toFinset) (b.second.flatMap rootLines) by simp [frameKernel]]
  rw [avoid_add n host H _ _ _ sep.2,Finset.union_comm,avoid_add n host H _ _ _ sep.1]

private theorem tail_regular (n : ℕ) (a : Block) (bs : List Block) (sub : ∀b∈bs,separated n a b) :
    separated n a ⟨totalFirst bs,totalSecond bs⟩ := by
  constructor
  · intro p hp u hu e;obtain ⟨b,hb,hp⟩:=List.mem_flatMap.mp hp;exact (sub b hb).1 p hp u hu e
  · intro p hp u hu e;obtain ⟨b,hb,hu⟩:=List.mem_flatMap.mp hu;exact (sub b hb).2 p hp u hu e

def density (n : ℕ) (host : Finset GridPoint) (H α β : ℚ) (I Q : List GridPoint) := α^I.length*β^Q.length*HostAverage.kernels n host H I Q

/-- Equality of the complete Section 3 coefficient with the reference
block product, before summing over any free coordinates. -/
theorem regular_blocks (n : ℕ) (host : Finset GridPoint) (H α β : ℚ) (bs : List Block) (reg : bs.Pairwise (separated n)) :
    density n host H α β (totalFirst bs) (totalSecond bs) =
      (bs.map (fun b=>density n host H α β b.first b.second)).prod := by
  induction bs with
  | nil => simp [density,totalFirst,totalSecond,product_over_lines,frameKernel]
  | cons b bs ih =>
    obtain ⟨sep,tail⟩:=List.pairwise_cons.mp reg
    have fact:=pair_product n host H b ⟨totalFirst bs,totalSecond bs⟩ (tail_regular n b bs sep)
    simp only [totalFirst,totalSecond,List.flatMap_cons,List.map_cons,List.prod_cons]
    rw [←ih tail]
    dsimp only [totalFirst,totalSecond] at fact ⊢
    simp only [density,List.length_append,pow_add,fact]
    ring
end
end NoFourCircle.HostRegularDensity
