import NoFourOnACircleV3_3_ArithmeticTauSummation

/-! # The weighted sum over three tau factorizations -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

def tauNorms (t : TauConfiguration) : Fin 3 → ℕ := fun i => tauFactorWeight (t i)

/-- All divisor and Gaussian multiplicities can be summed over the
positive norm identity with only an arbitrarily small power loss. -/
theorem tau_configuration_weight_sum (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ E : ℕ,1≤E→∀ K : Finset TauConfiguration,∀ A B : ℝ,
      0≤A→0≤B→
      (∀ t∈K,∀ i,0<tauNorms t i)→
      (∀ t∈K,tauNorms t 0+tauNorms t 2=tauNorms t 1)→
      (∀ t∈K,tauNorms t 1≤E)→
      (∑ t∈K,(A/(tauNorms t 1:ℝ)^2+B))≤C*(E:ℝ)^ε*(A+B*(E:ℝ)^2) := by
  classical
  obtain ⟨C,cp,cb⟩ := tau_configuration_card_subpower (ε/2) (by linarith)
  obtain ⟨H,hp,hb⟩ := harmonic_interval_subpower (ε/2) (by linarith)
  refine ⟨C*(H+1),mul_pos cp (by linarith),?_⟩
  intro E e1 K A B ap bp positive additive bounded
  let T := K.image tauNorms
  let F (v : Fin 3 → ℕ) := K.filter (fun t => tauNorms t=v)
  have tp (v : Fin 3 → ℕ) (hv : v∈T) : ∀ i,0<v i := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact positive t ht
  have ta (v : Fin 3 → ℕ) (hv : v∈T) : v 0+v 2=v 1 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact additive t ht
  have tb (v : Fin 3 → ℕ) (hv : v∈T) : v 1≤E := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact bounded t ht
  have counts (v : Fin 3 → ℕ) (hv : v∈T) : ((F v).card:ℝ)≤C*(E:ℝ)^(ε/2) := by
    apply cb E v
    · intro i
      refine ⟨tp v hv i,?_⟩
      have pos:=tp v hv
      have add:=ta v hv
      have bound:=tb v hv
      fin_cases i
      · change v 0≤E;omega
      · change v 1≤E;omega
      · change v 2≤E;omega
    · intro t ht i
      have eq : tauNorms t=v := (Finset.mem_filter.mp ht).2
      exact congrFun eq i
  have fiber (v : Fin 3 → ℕ) (hv : v∈T) :
      (∑ t∈F v,(A/(tauNorms t 1:ℝ)^2+B))≤
        (C*(E:ℝ)^(ε/2))*(A/(v 1:ℝ)^2+B) := by
    have eq : (∑ t∈F v,(A/(tauNorms t 1:ℝ)^2+B))=
        ((F v).card:ℝ)*(A/(v 1:ℝ)^2+B) := by
      calc
        _ = ∑ _t∈F v,(A/(v 1:ℝ)^2+B) := Finset.sum_congr rfl (fun t ht => by
          have eq : tauNorms t=v := (Finset.mem_filter.mp ht).2
          rw [eq])
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
    rw [eq]
    exact mul_le_mul_of_nonneg_right (counts v hv) (by positivity)
  have fibers := Finset.sum_fiberwise_of_maps_to (s:=K) (t:=T) (g:=tauNorms)
    (fun t ht => Finset.mem_image_of_mem _ ht) (fun t => A/(tauNorms t 1:ℝ)^2+B)
  have sum := Finset.sum_le_sum (fun v hv => fiber v hv)
  change (∑ v∈T,∑ t∈K.filter (fun t => tauNorms t=v),(A/(tauNorms t 1:ℝ)^2+B))≤_ at sum
  rw [fibers,← Finset.mul_sum] at sum
  have arithmetic := additive_triple_weight_sum T E A B ap bp tp ta tb
  have h := hb E e1
  have er : (1:ℝ)≤E := by exact_mod_cast e1
  have power := Real.one_le_rpow er (show 0≤ε/2 by linarith)
  have hpw : 1≤(H+1)*(E:ℝ)^(ε/2) := by nlinarith only [power,hp]
  have hlarge : (∑ n∈Finset.Icc 1 E,1/(n:ℝ))≤(H+1)*(E:ℝ)^(ε/2) := by
    have powerpos := Real.rpow_nonneg (Nat.cast_nonneg E) (ε/2)
    nlinarith only [h,powerpos]
  have large : A*(∑ n∈Finset.Icc 1 E,1/(n:ℝ))+B*(E:ℝ)^2≤
      ((H+1)*(E:ℝ)^(ε/2))*(A+B*(E:ℝ)^2) := by
    have ah:=mul_le_mul_of_nonneg_left hlarge ap
    have bh:=mul_le_mul_of_nonneg_right hpw (show 0≤B*(E:ℝ)^2 by positivity)
    nlinarith only [ah,bh]
  have powers : (E:ℝ)^(ε/2)*(E:ℝ)^(ε/2)=(E:ℝ)^ε := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one er)]
    congr 1
    ring
  calc
    _ ≤ (C*(E:ℝ)^(ε/2))*(∑ v∈T,(A/(v 1:ℝ)^2+B)) := sum
    _ ≤ (C*(E:ℝ)^(ε/2))*(A*(∑ n∈Finset.Icc 1 E,1/(n:ℝ))+B*(E:ℝ)^2) :=
      mul_le_mul_of_nonneg_left arithmetic (by positivity)
    _ ≤ (C*(E:ℝ)^(ε/2))*(((H+1)*(E:ℝ)^(ε/2))*(A+B*(E:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left large (by positivity)
    _ = _ := by linear_combination C*(H+1)*(A+B*(E:ℝ)^2)*powers

end
end NoFourCircle.Arithmetic
