import NoFourOnACircleV3_3_ArithmeticSharpEightSmall
import NoFourOnACircleV3_3_ArithmeticSharpEightLarge

/-! # HK Lemma 8 at theta = 2/5 -/
namespace NoFourCircle.Arithmetic
noncomputable section
open SideParameters
open scoped BigOperators

theorem hk8_large_factor_product (v : SideParameters) (good : Good v)
    (D : ℕ) (dp : 0<D) (range : area v 4≤2*D)
    (large : (D:ℝ)^(4/5:ℝ)≤v 9) :
    ((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^(2/5:ℝ) := by
  have dr : (0:ℝ)<D := by exact_mod_cast dp
  have a0:=(area_le_total v good.2.2 0).trans range
  have a2:=(area_le_total v good.2.2 2).trans range
  have product:=Nat.mul_le_mul a0 a2
  have one : 1≤v 0*v 2 := Nat.mul_pos (good.1 0) (good.1 2)
  have drop : (v 9)^2*(v 5*v 6*v 7*v 8)≤4*D^2 := by
    have h:=Nat.mul_le_mul_right ((v 9)^2*(v 5*v 6*v 7*v 8)) one
    change (v 0*v 5*v 6*v 9)*(v 2*v 7*v 8*v 9)≤(2*D)*(2*D) at product
    nlinarith only [product,h]
  have realdrop : ((v 5*v 6*v 7*v 8:ℕ):ℝ)*(v 9:ℝ)^2≤4*(D:ℝ)^2 := by
    exact_mod_cast (by nlinarith only [drop] :
      (v 5*v 6*v 7*v 8)*(v 9)^2≤4*D^2)
  have sq : (D:ℝ)^(8/5:ℝ)≤(v 9:ℝ)^2 := by
    have h:=mul_le_mul large large (by positivity) (by positivity)
    rw [←Real.rpow_add dr] at h
    norm_num at h
    nlinarith only [h]
  have powers : (D:ℝ)^(2/5:ℝ)*(D:ℝ)^(8/5:ℝ)=(D:ℝ)^2 := by
    rw [←Real.rpow_add dr]
    norm_num [Real.rpow_two]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos dr (8/5:ℝ))).mp
  calc
    ((v 5*v 6*v 7*v 8:ℕ):ℝ)*(D:ℝ)^(8/5:ℝ)≤
        ((v 5*v 6*v 7*v 8:ℕ):ℝ)*(v 9:ℝ)^2 :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _≤4*(D:ℝ)^2 := realdrop
    _=(4*(D:ℝ)^(2/5:ℝ))*(D:ℝ)^(8/5:ℝ) := by rw [mul_assoc,powers]

theorem hk8_sharp_weight_sum (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D : ℕ,0<D→∀ T : Finset SideParameters,
      (∀ v∈T,Good v)→
      (∀ v∈T,D≤area v 4 ∧ area v 4≤2*D)→
      (∀ v∈T,((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^(3/5:ℝ))→
      (∑ v∈T,weight v)≤C*(D:ℝ)^(2/5+ε) := by
  classical
  obtain ⟨A,ap,ab⟩ := hk8_small_factor_weight_sum ε ep
  obtain ⟨B,bp,bb⟩ := hk8_small_product_weight_sum ε ep
  refine ⟨A+B,add_pos ap bp,?_⟩
  intro D dp T good range product
  let L:=T.filter (fun v => (v 9:ℝ)≤(D:ℝ)^(4/5:ℝ))
  let U:=T.filter (fun v => ¬(v 9:ℝ)≤(D:ℝ)^(4/5:ℝ))
  have lh:=ab D dp L
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (fun v hv => product v (Finset.mem_filter.mp hv).1)
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have uh:=bb D dp U
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (by
      intro v hv
      obtain ⟨mem,large⟩ := Finset.mem_filter.mp hv
      exact hk8_large_factor_product v (good v mem) D dp (range v mem).2
        (le_of_lt (lt_of_not_ge large)))
  have split : (∑ v∈L,weight v)+(∑ v∈U,weight v)=∑ v∈T,weight v :=
    Finset.sum_filter_add_sum_filter_not T _ _
  nlinarith only [lh,uh,split]

end
end NoFourCircle.Arithmetic
