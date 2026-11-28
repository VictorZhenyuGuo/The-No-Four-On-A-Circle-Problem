import NoFourOnACircleV3_2_PhysicalLeafAxes
import NoFourOnACircleV3_2_PhysicalRecordEstimate

/-! # Fixed-order comparison with the independent square line masses and the one shared-axis table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance SecondGraph FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

def modelVacancies {c n} (E : Construction c n) (C : Finset Axis) :=∏a∈C,(1-(model E).occupancy a)

def leafError {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (C : Finset Axis) : ℝ :=
  let bad:=Finset.univ\admissibleEntries r C
  (3*(2:ℝ)^C.card*envelope n E.H (2*Fintype.card ι+2*C.card))*((4:ℝ)^Fintype.card ι/(n:ℝ)^prescribed r)+
  ((|∑u∈bad,coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) C|:ℚ):ℝ)+
  ((|∑u∈bad,coefficient r u*referenceEntry E r u*modelVacancies E C|:ℚ):ℝ)

/-- No unspecified axis map or geometric normal remains in this leaf
estimate. Its principal mass is the actual square's model occupancy. -/
theorem geometric_leaf {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (width : (100:ℝ)≤E.H)
    (i : Index (R n)) (r : ι→Demand n) (hd : ∀j,(r j).d∈dirs (R n))
    (C : Finset Axis) (axes : ∀a∈C,physicalAxis n a) (dim : 2*Fintype.card ι+2*C.card≤R n) :
    ((|recordVacancy E r C-(∏j,independent (r j) E.α E.β E.H)*modelVacancies E C|:ℚ):ℝ)≤leafError E r C := by
  let key (a : Axis) : Index (R n)×ℤ:= if h:physicalAxis n a then (h.choose,h.choose_spec.choose) else (i,0)
  have eq (a) (ha : a∈C) : a=commonAxis (key a).1 (key a).2:=by
    have h:=axes a ha
    simp only [key,dif_pos h]
    exact h.choose_spec.choose_spec
  have bound:=real_gated_records E law α β small width r hd C (fun a=>(key a).1) (fun a=>(key a).2) eq dim
  have val:=gates_are_table E C _ _ eq
  change refVacancies E _ C=modelVacancies E C at val
  dsimp only at bound
  rw [val] at bound
  exact bound

def sumLeaves {r n p q U V} (F : @Table r n p q U V) (cost : Finset Axis→ℝ) : List (Selector r)→List Axis→ℝ
  | [],A=>cost A.toFinset
  | s::T,A=>sumLeaves F cost T A+sumLeaves F cost T (A++selectedAxes F s)

theorem leaf_error_sum {r n p q U V} (F : @Table r n p q U V) (T : List (Selector r)) (A : List Axis)
    (f g : Finset Axis→ℚ) (cost : Finset Axis→ℝ)
    (b : ∀C∈leaves F T A,((|f C-g C|:ℚ):ℝ)≤cost C) :
    ((|signedLeaves F f T A-signedLeaves F g T A|:ℚ):ℝ)≤sumLeaves F cost T A := by
  induction T generalizing A with
  | nil => exact b _ (Finset.mem_singleton_self _)
  | cons s T ih =>
    have h₁:=ih A (fun C h=>b C (Finset.mem_union_left _ h))
    have h₂:=ih (A++selectedAxes F s) (fun C h=>b C (Finset.mem_union_right _ h))
    simp only [signedLeaves,sumLeaves]
    rw [show ∀a b c d:ℚ,a-b-(c-d)=(a-c)+(-(b-d)) by intros;ring]
    exact ((Rat.cast_le (K:=ℝ)).mpr (abs_add_le ..)).trans (by rw [Rat.cast_add,abs_neg];exact add_le_add h₁ h₂)

theorem leaf_linear {r n p q U V} (F : @Table r n p q U V) (T : List (Selector r)) (A : List Axis)
    (v : Finset Axis→ℚ) (g : ℚ) : signedLeaves F (fun C=>g*v C) T A=g*signedLeaves F v T A := by
  induction T generalizing A with
  | nil =>rfl
  | cons s T ih =>rw [signedLeaves,signedLeaves,ih,ih,mul_sub]

/-- Same fixed T on both sides. The physical and formal sides use all
four original label combinations, and both read exactly one table entry
and one vacancy factor for each coincident geometric object. -/
theorem square_fixed_comparison {c n} (E : Construction c n) (law : PatternLaw E) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (small : 2*W E.H≤n) (width : (100:ℝ)≤E.H) (e f : Chord)
    (U V : Finset (Index (R n))) (he : Forced n e.1 f.1 U V e) (hf : Forced n e.1 f.1 U V f)
    (u v : Direction→Bool) (old : ∀i∈indexes (R n) u,key e.1 i∈merged e.1 f.1 U V)
    (new : ∀i∈indexes (R n) v,key f.1 i∈merged e.1 f.1 U V)
    (T : List (Selector (R n))) (selected : ∀s∈T,key s.root s.i∈merged e.1 f.1 U V)
    (roots : ∀s∈T,s.root=e.1 ∨ s.root=f.1)
    (dim : ∀F : Table n e.1 f.1 U V,2*Fintype.card (Slots e.1 f.1 U V)+2*((twoRootAxes e f u v F).length+T.length)≤R n) :
    let M:=asExperiment E;let m:=model E
    let r:=demands n e.1 f.1 U V
    let P:=fixedOrder (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f v)) (T.map Selector.test)
    let A:=fun F=>twoRootAxes e f u v F;let w:=twoRootCoefficient he hf m u v
    let lawF:=fun F=>∏j,independent (r F j) E.α E.β E.H
    ((|(∑j∈M.atoms,M.law.mass j*eval (M.first j) (M.second j) P)-
      ∑F : Table n e.1 f.1 U V,w F*(lawF F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤
      ∑F : Table n e.1 f.1 U V,(|w F|:ℝ)*sumLeaves F (leafError E (r F)) T (A F) := by
  intro X m r P A w lawF
  have exactLaw:=physical_fixed_roots E m rfl e f U V he hf u v old new T selected
  change (∑j∈X.atoms,X.law.mass j*eval (X.first j) (X.second j) P)=∑F,w F*signedLeaves F (recordVacancy E (r F)) T (A F) at exactLaw
  rw [exactLaw,←Finset.sum_sub_distrib]
  refine ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum;intro F _
  rw [←mul_sub,abs_mul,Rat.cast_mul,Rat.cast_abs,←leaf_linear]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply leaf_error_sum
  intro C hC
  have between (s) (hs : s∈T) : s.root∈grid n := (roots s hs).elim (fun eq=>eq.symm ▸he.point₁) (fun eq=>eq.symm ▸hf.point₁)
  have ax (a) (ha : a∈A F) : physicalAxis n a := (List.mem_append.mp ha).elim (base_physical E F e.1 he.point₁ _ a) (base_physical E F f.1 hf.point₁ _ a)
  have info:=leaf_resources E F T between (A F) ax C hC
  have rank:=dim F
  change 2*Fintype.card (Slots e.1 f.1 U V)+2*((A F).length+T.length)≤R n at rank
  exact geometric_leaf E law α β small width he.i (r F) (demands_heavy n e.1 f.1 U V F) C info.2 (by omega)

end
end NoFourCircle.ThirdLayer.MergedRootLines
