import NoFourOnACircleV3_2_OuterPositiveCost
import NoFourOnACircleV3_2_SquareLeafComparison

/-! # The regular part of the error after summing all complete positive tables -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PaperScale FrozenLine TwoColourPopulation PopulationTransfer LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

def regularLeaf {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (C : Finset Axis) : ℝ :=
  (3*(2:ℝ)^C.card*envelope n E.H (2*Fintype.card ι+2*C.card))*((4:ℝ)^Fintype.card ι/(n:ℝ)^prescribed r)

def irregularLeaf {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (C : Finset Axis) : ℝ :=
  let bad:=Finset.univ\admissibleEntries r C
  ((|∑u∈bad,coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) C|:ℚ):ℝ)+
  ((|∑u∈bad,coefficient r u*referenceEntry E r u*modelVacancies E C|:ℚ):ℝ)

theorem split_leaf_error {r n p q U V} (F : @Table r n p q U V) {ι : Type*} [Fintype ι] {c} (E : Construction c n)
    (D : ι→Demand n) (T : List (Selector r)) (A : List Axis) :
    sumLeaves F (leafError E D) T A=sumLeaves F (regularLeaf E D) T A+sumLeaves F (irregularLeaf E D) T A := by
  induction T generalizing A with
  | nil => unfold sumLeaves leafError regularLeaf irregularLeaf;ring
  | cons t T ih=>simp only [sumLeaves,ih];ring

private theorem count_leaves {r n p q U V} (F : @Table r n p q U V) (T : List (Selector r)) (A : List Axis)
    (f : Finset Axis→ℝ) (C : ℝ) (cap : ∀a : Finset Axis,a.card≤A.length+T.length→f a≤C) :
    sumLeaves F f T A≤(2:ℝ)^T.length*C := by
  induction T generalizing A with
  | nil=>simpa [sumLeaves] using cap A.toFinset (by simpa using List.toFinset_card_le A)
  | cons t T ih=>
    have dim:=selected_length F t
    have l:=ih A (fun a ha=>cap a (by simp only [List.length_cons];omega))
    have b:=ih (A++selectedAxes F t) (fun a ha=>cap a (by simp only [List.length_append] at ha;simp only [List.length_cons];omega))
    apply (add_le_add l b).trans_eq
    simp only [List.length_cons,pow_succ];ring

def regularFactor {c n} (E : Construction c n) (m Q v : ℕ) : ℝ :=
  (2:ℝ)^v*(3*2^Q*envelope n E.H (2*m+2*Q)*4^m)

theorem normalized_leaf_budget {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V)
    (T : List (Selector (R n))) (A : List Axis) (Q : ℕ) (ha : A.length+T.length≤Q) :
    sumLeaves F (regularLeaf E (demands n p q U V F)) T A ≤
    regularFactor E (Fintype.card (Slots p q U V)) Q T.length/(n:ℝ)^prescribed (demands n p q U V F) := by
  let r:=demands n p q U V F
  let m:=Fintype.card (Slots p q U V)
  let b:=(3*(2:ℝ)^Q*envelope n E.H (2*m+2*Q))*((4:ℝ)^m/(n:ℝ)^prescribed r)
  have cap (C : Finset Axis) (h : C.card≤A.length+T.length) : regularLeaf E r C≤b := by
    have hp:=h.trans ha
    have env:=envelope_mono n (H:=(E.H:ℝ)) (by exact_mod_cast E.width) (show 2*m+2*C.card≤2*m+2*Q by omega)
    have epos : 0≤envelope n E.H (2*m+2*C.card):=by unfold envelope;positivity
    have x:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ)≤3)) env epos (by positivity)) (by positivity)
  apply (count_leaves F T A _ b cap).trans_eq
  dsimp [b,regularFactor];ring

/-- The first summand of each actual mixed fixed-order error has now
been integrated over its complete table, including all free positive
labels. The remaining denominator is exactly the number of external
labels specified in the template P. -/
theorem integrated_regular_budget {c n p q U V} (E : Construction c n) (P : @Table (R n) n p q U V)
    (B : Finset (Table n p q U V)) (extend : ∀F∈B,extendsRecord P F) (T : List (Selector (R n)))
    (A : Table n p q U V→List Axis) (Q : ℕ) (ha : ∀F∈B,(A F).length+T.length≤Q)
    (w : Table n p q U V→ℚ) (K : ℝ) (kp : 0≤K) (bound : ∀F∈B,(|w F|:ℝ)≤K) :
    let m:=Fintype.card (Slots p q U V)
    let r:=demands n p q U V
    (∑F∈B,(|w F|:ℝ)*sumLeaves F (regularLeaf E (r F)) T (A F)) ≤
      (K*regularFactor E m Q T.length)*4^m/(n:ℝ)^prescribed (r P) := by
  intro m r
  let C:=regularFactor E m Q T.length
  have cp : 0≤C:=by unfold C regularFactor envelope;positivity
  calc
    _ ≤ ∑F∈B,(K*C)/(n:ℝ)^prescribed (r F) := by
      apply Finset.sum_le_sum;intro F hF
      have b:=normalized_leaf_budget E F T (A F) Q (ha F hF)
      exact ((mul_le_mul_of_nonneg_left b (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (bound F hF) (by dsimp only [C] at cp;exact div_nonneg cp (by positivity))).trans_eq (mul_div_assoc ..).symm))
    _ ≤ _ := by
      have h:=(Rat.cast_le (K:=ℝ)).mpr (positive_table_cost E.positive P B extend)
      simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one] at h
      have t:=mul_le_mul_of_nonneg_left h (mul_nonneg kp cp)
      simpa only [Finset.mul_sum,←mul_div_assoc,mul_one] using t

end
end NoFourCircle.ThirdLayer.MergedRootLines
