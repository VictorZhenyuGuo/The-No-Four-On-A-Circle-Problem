import NoFourOnACircleV3_2_ChordExceptions
import NoFourOnACircleV3_2_SignedExceptions

/-! # Line exceptions at every truncation order in the actual population

A coordinate represents a distinct old site after identifications. The marked
coordinate satisfies one extra incidence or perpendicular bisector equation.
All the other coordinates may range on different heavy lines. -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open FirstSource RootTestGeometry TwoAxisRoots JointPattern JointPattern.History
open PaperPattern.Rejection PopulationTransfer RowConditional PaperScale FirstDirections SecondGraph RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

def box {k : ℕ} (n : ℕ) (support : Fin k→Carrier) := Fintype.piFinset (fun i=>sites n (support i))

theorem box_card {k : ℕ} (n : ℕ) (support : Fin k→Carrier) : (box n support).card≤n^k := by
  rw [box,Fintype.card_piFinset]
  simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset (Fin k)))=>line_card n (support i).d (support i).nz (support i).p)

inductive Equation (k : ℕ) where
  | incidence (direction : Direction) (anchor : (Fin k→Site)→Site)
  | bisector (partner : (Fin k→Site)→Site) (target : (Fin k→Site)→ℤ)

def Equation.holds {k : ℕ} (e : Equation k) (l : Carrier) (x : Site) (ys : Fin k→Site) : Prop :=
  match e with
  | .incidence d p => aligned d (p ys) x=true
  | .bisector p f => Pools.polar (point l.d) (point x) (point (p ys))=f ys

def Equation.proper {k : ℕ} (e : Equation k) (n : ℕ) (l : Carrier) (support : Fin k→Carrier) : Prop :=
  match e with
  | .incidence d p => ∀ys∈box n support,properPin l (p ys) d
  | .bisector _ _ => True

def marks {k : ℕ} (a : Site×(Fin k→Site)) := insert a.1 (Finset.univ.image a.2)

def choices {k : ℕ} (n : ℕ) (l : Carrier) (support : Fin k→Carrier) (e : Equation k) :=
  ((sites n l) ×ˢ box n support).filter (fun a=> (marks a).card=k+1 ∧ e.holds l a.1 a.2)

theorem choices_card {k : ℕ} (n : ℕ) (l : Carrier) (support : Fin k→Carrier) (e : Equation k)
    (safe : e.proper n l support) : (choices n l support e).card≤n^k := by
  apply LE.le.trans _ (box_card n support)
  cases e with
  | incidence d p =>
    apply Finset.card_le_card_of_injOn Prod.snd (fun a ha=>(Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)
    intro a ha b hb eq
    apply Prod.ext _ eq
    have ar:=Finset.mem_filter.mp ha
    have br:=Finset.mem_filter.mp hb
    have hf : (pins n l (p a.2) d).card≤1:=pin_count n l (p a.2) d (safe _ (Finset.mem_product.mp ar.1).2)
    apply Finset.card_le_one_iff.mp hf
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp ar.1).1,ar.2.2⟩
    · rw [eq];exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp br.1).1,br.2.2⟩
  | bisector p f =>
    apply LE.le.trans _ (chord_count n l (box n support) p f)
    apply Finset.card_le_card
    intro a ha
    obtain ⟨xy,_,eq⟩:=Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨xy,eq⟩

/-- For any genuine free line family, the exceptional signed sum saves one
factor of n relative to the probability of the fixed distinct old sites. -/
theorem physical_line_loss {n k : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ)
    (ap : 0≤α) (a1 : α≤1) (ep : ε≤1) (hs : 0≤E.threshold)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (T : Finset Site) (l : Carrier) (support : Fin k→Carrier) (e : Equation k) (safe : e.proper n l support)
    (coeff : Site×(Fin k→Site)→E.law.Ω→ℚ) (K : ℚ) (kp : 0≤K)
    (bounded : ∀i∈choices n l support e,∀o∈E.atoms,|coeff i o|≤K)
    (small : T.card+(k+1)≤cap) (rank : T.card+(k+1)≤(B n)^10001) :
    |signedChoices E.atoms E.law.mass (oldUnion E) T (choices n l support e) marks coeff| ≤
      (4*((2*W E.height)/n)^T.card)*K*(2*W E.height)^(k+1)/n := by
  exact actual_signed_choices E α ε cap ap a1 ep hs law T (choices n l support e) marks coeff K kp bounded k
    (fun i hi=>(Finset.mem_filter.mp hi).2.1) (choices_card n l support e safe) small rank

end
end NoFourCircle.ThirdLayer.LineExceptions
