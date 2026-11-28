import NoFourOnACircleV3_3_ArithmeticSmallTauModel

/-! # The completed finite small-tau estimate -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- HK Lemma 9 in an explicit finite, diameter-compatible form. The radius
budget is a squared-distance budget; the only logarithm retained is its
dyadic decomposition factor. -/
theorem small_tau_parameter_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ E Z R : ℕ,1≤E→0<Z→∀ Q : Finset SmallTauPoint,
      (∀ q∈Q,SmallTauModel q)→
      (∀ q∈Q,tauRight q.1 1^2*gaussianNorm (tauGaussian q.1 1)*Z*
        (gaussianNorm (q.2 1)*gaussianNorm (q.2 3))≤R)→
      (∀ q∈Q,tauNorms q.1 1≤E)→
      (Q.card:ℝ)*(Z:ℝ)≤C*(E:ℝ)^ε*(R.log2+1:ℝ)*((R:ℝ)+(E:ℝ)^2*Z) := by
  classical
  obtain ⟨C,cp,cb⟩ := tau_configuration_weight_sum ε ep
  refine ⟨93312*C,mul_pos (by norm_num) cp,?_⟩
  intro E Z R e1 zp Q models budget small
  let K := Q.image Prod.fst
  let F (t : TauConfiguration) := Q.filter (fun q => q.1=t)
  have fiber (t : TauConfiguration) (ht : t∈K) :
      ((F t).card:ℝ)*Z≤93312*(R.log2+1:ℝ)*((R:ℝ)/(tauNorms t 1:ℝ)^2+Z) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    let S := (F q.1).image Prod.snd
    have count := sigma_family_count
      (tauLeft q.1 1) (tauRight q.1 1) (tauRight q.1 0) (tauRight q.1 2)
      (tauLeft q.1 0) (tauLeft q.1 2) Z R
      ((models q hq).factorsPositive 1).1 ((models q hq).factorsPositive 1).2.1 zp
      (tauGaussian q.1 0) (tauGaussian q.1 1) (tauGaussian q.1 2)
      ((models q hq).factorsPositive 1).2.2 S (models q hq).coefficients
      (by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
        exact (models r (Finset.mem_filter.mp hr).1).sigmaPrimitive)
      (by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
        exact (models r (Finset.mem_filter.mp hr).1).sigmaPositive)
      (by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
        simpa only [eq] using (models r hr).first)
      (by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
        simpa only [eq] using (models r hr).second)
      (by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
        simpa only [eq] using budget r hr)
    have card : S.card=(F q.1).card := Finset.card_image_iff.mpr (by
      intro r hr s hs eq
      have re : r.1=q.1 := (Finset.mem_filter.mp hr).2
      have se : s.1=q.1 := (Finset.mem_filter.mp hs).2
      exact Prod.ext (re.trans se.symm) eq)
    rw [card] at count
    change (F q.1).card*((tauNorms q.1 1)^2*Z)≤
      (R.log2+1)*(4*((tauNorms q.1 1)^2*Z)+93312*R) at count
    have cast : ((F q.1).card:ℝ)*((tauNorms q.1 1:ℝ)^2*Z)≤
        (R.log2+1:ℝ)*(4*((tauNorms q.1 1:ℝ)^2*Z)+93312*R) := by exact_mod_cast count
    have np : (0:ℝ)<tauNorms q.1 1 := by exact_mod_cast (models q hq).norm_positive 1
    have divided : ((F q.1).card:ℝ)*Z≤
        (R.log2+1:ℝ)*(4*(Z:ℝ)+93312*((R:ℝ)/(tauNorms q.1 1:ℝ)^2)) := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos np)).mp
      convert cast using 1 <;> field_simp
    have lp : (0:ℝ)≤(R.log2+1:ℝ) := by positivity
    have zz : (0:ℝ)≤Z := Nat.cast_nonneg Z
    nlinarith only [divided,mul_nonneg lp zz]
  have positive (t : TauConfiguration) (ht : t∈K) : ∀ i,0<tauNorms t i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact (models q hq).norm_positive
  have additive (t : TauConfiguration) (ht : t∈K) : tauNorms t 0+tauNorms t 2=tauNorms t 1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact (models q hq).normIdentity
  have bounded (t : TauConfiguration) (ht : t∈K) : tauNorms t 1≤E := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact small q hq
  have weighted := cb E e1 K R Z (Nat.cast_nonneg R) (Nat.cast_nonneg Z) positive additive bounded
  have cards : (Q.card:ℝ)=∑ t∈K,((F t).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image Prod.fst Q
  calc
    (Q.card:ℝ)*Z=∑ t∈K,((F t).card:ℝ)*Z := by rw [cards,Finset.sum_mul]
    _ ≤ ∑ t∈K,93312*(R.log2+1:ℝ)*((R:ℝ)/(tauNorms t 1:ℝ)^2+Z) :=
      Finset.sum_le_sum (fun t ht => fiber t ht)
    _ = (93312*(R.log2+1:ℝ))*(∑ t∈K,((R:ℝ)/(tauNorms t 1:ℝ)^2+Z)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (93312*(R.log2+1:ℝ))*(C*(E:ℝ)^ε*((R:ℝ)+Z*(E:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left weighted (by positivity)
    _ = _ := by ring

end
end NoFourCircle.Arithmetic
