import NoFourOnACircleV3_2_SecondTail
import NoFourOnACircleV3_2_RejectedSampler
import NoFourOnACircleV3_2_SamplerWeights

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale SecondMatching
noncomputable section
attribute [local instance] Classical.propDecidable

def codeLimit (n : ℕ) := ⌊(n:ℝ)^(1/10:ℝ)⌋₊

theorem code_monotone {n : ℕ} (hn : 1≤n) (old : Finset (Site n))
    (ok : (G₂ n old).CodegreeCap (codeLimit n)) : (G₂ n old).CodegreeCap (codeCap n) := by
  intro u v ne
  apply (ok u v ne).trans
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

abbrev secondScale (n : ℕ) (H σ : ℚ) :=
  paperIntensity n (List.finRange (2*(inventory (R n)).length)) (pairedTheta (R n)) (D₂ n H σ)

def commonGood {n : ℕ} (old : Finset (Site n)) (H σ : ℚ) (target : List (Site n)) : Bool :=
  decide ((G₂ n old).CodegreeCap (codeLimit n) ∧ (G₂ n old).IsMatching target ∧ ∀e∈target,e∈eligible old H σ)

def actualProb {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (target : List (Site n)) : ℚ :=
  if h : (G₂ n old).CodegreeCap (codeLimit n)
  then afterOld w old H σ hp (code_monotone hn old h) lo hi target
  else if target.isEmpty then 1 else 0

theorem rejected_zero {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (target : List (Site n))
    (nd : target.Nodup) (ne : target≠[]) (bad : commonGood old H σ target=false) :
    actualProb w hn old H σ hp lo hi target=0 := by
  rw [actualProb]
  split
  · next code =>
      unfold afterOld
      apply sampler_zero _ _ _ _ _ _ _ ne nd
      intro pair
      have yes : commonGood old H σ target=true := decide_eq_true ⟨code,pair⟩
      simp [bad] at yes
  · simp [List.isEmpty_iff,ne]

theorem conditional_for_checks {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ η : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (target : List (Site n))
    (nd : target.Nodup) (ne : target≠[]) (size : target.length≤(B n)^10001) (fail : failMass old H σ hp≤η) :
    let S:=secondScale n H σ
    let ε:=NibbleScale.scale (B n) (-51000)
    let t:=Nibble.product (target.map (rootWeight H old))/(W H)^target.length
    let v:=actualProb w hn old H σ hp lo hi target
    if commonGood old H σ target then (1-ε)*S^target.length*(t-η)≤v ∧ v≤(1+ε)*S^target.length*t else v=0 := by
  dsimp only
  split
  · next yes =>
      have h := of_decide_eq_true (show decide (_ ∧ _ ∧ _)=true from yes)
      have code:=code_monotone hn old h.1
      rw [actualProb,dif_pos h.1]
      have law:=second_law w old H σ hp code lo hi target h.2.1 ne h.2.2 size
      have one : (1:ℚ)<B n := by exact_mod_cast (show 1<B n by have := w.base;omega)
      have eps := (zpow_lt_one_of_neg₀ one (show (-51000:ℤ)<0 by decide)).le
      have pos:= (actual_intensity w old _ code lo hi).1
      exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left fail _)
        (mul_nonneg (sub_nonneg.mpr eps) (pow_nonneg pos _))).trans law.1,law.2⟩
  · next no => exact rejected_zero w hn old H σ hp lo hi target nd ne (Bool.eq_false_iff.mpr no)

/-- Uniform over every old history, even when the requested sites collide,
have been clipped, or the global codegree check rejects the old graph. -/
theorem all_histories_upper {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ : ℚ)
    (hp : 2<H) (hs : 0≤σ) (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n)
    (target : List (Site n)) (nd : target.Nodup) (ne : target≠[]) (size : target.length≤(B n)^10001) :
    actualProb w hn old H σ hp lo hi target≤2*(W H/n)^target.length := by
  have np : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have wp : 0<W H := pow_pos (by linarith) _
  rw [actualProb]
  split
  · next h =>
      let G := G₂ n old
      let D := D₂ n H σ
      let S := secondScale n H σ
      let ε := NibbleScale.scale (B n) (-51000)
      have code := code_monotone hn old h
      have bounds:=actual_intensity w old (D:ℝ) code lo hi
      have realLim : (D:ℝ)*(S:ℝ)≤1 :=
        bounds.2.2.trans (sub_le_self 1 (by positivity))
      have lim : D*S≤1 := by exact_mod_cast realLim
      have s0 : 0≤S:=bounds.1
      have scaled : S≤W H/n := by
        apply (le_div_iff₀ np).mpr
        have q := (div_le_iff₀ wp).mp (show ((1+2*σ)*n*S)/(W H)≤1 by
          simpa only [D,D₂,div_mul_eq_mul_div] using lim)
        nlinarith only [q,mul_nonneg (mul_nonneg hs np.le) s0]
      have base : (1:ℚ)<B n := by exact_mod_cast (show 1<B n by have := w.base;omega)
      have e0 : 0≤ε:= (zpow_pos (zero_lt_one.trans base) _).le
      have e1 : ε≤1 := (zpow_lt_one_of_neg₀ base (show (-51000:ℤ)<0 by decide)).le
      let test := degreePass G (coeff (R n)) D
      let law := fun ys ok=>actualKernel w old (D:ℝ) code lo hi ys (real_pass old D ys ok)
      let tree:= randomSubset (eligible old H σ) (coin old H) (coin_valid old H hp)
      have bound ys:=fibre_upper G ys target test law ne nd S ε _ s0 e0 size
        (fun a ok=>actual_uniform w old (D:ℝ) code lo hi a (real_pass old D a ok))
      have unif:=expect_dominated tree (fun ys=>fibre G ys target test law) (fun _=>(1+ε)*S^target.length) bound
      rw [expect_fixed] at unif
      exact unif.trans (mul_le_mul (by linarith : 1+ε≤2) (pow_le_pow_left₀ s0 scaled _) (pow_nonneg s0 _) (by norm_num))
  · simp [List.isEmpty_iff,ne];positivity
end
end NoFourCircle.SecondGraph
