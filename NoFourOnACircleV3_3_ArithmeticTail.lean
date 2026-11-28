import NoFourOnACircleV3_3_ArithmeticParameters

/-! # The weighted tail of triangle normalization parameters -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- The Gaussian normalization parameters have a convergent weighted tail
once their common-factor scale exceeds `D`. -/
theorem triangle_key_weight_tail {ε : ℝ} (ep : 0<ε) (e1 : ε<1) :
    ∃ C : ℝ,0<C ∧ ∀ D : ℝ,1≤D → ∀ K : Finset TriangleKey,
      (∀ k∈K,∀ i : Fin 5,0<k.coordinates i) →
      (∀ k∈K,D≤(8*k.c₁*k.c₂*k.c₃*gaussianContent k.δ*gaussianNorm k.δ:ℕ)) →
      (∑ k∈K,(1:ℝ)/(k.weight:ℝ))≤C*D^(-1+ε) := by
  classical
  obtain ⟨A,ap,representations⟩ := sumTwoSquares_card_subpower (ε/2) (by linarith)
  obtain ⟨B,bp,tail⟩ := rankin_five_tail ep e1
  refine ⟨A*B,mul_pos ap bp,fun D d1 K pos large => ?_⟩
  let T := K.image TriangleKey.coordinates
  let denominator : (Fin 5→ℕ) → ℝ := fun v =>
    (((v 0*v 1*v 2:ℕ):ℝ)^2*(v 3:ℝ)^4*(v 4:ℝ)^2)
  have tpos (v : Fin 5→ℕ) (hv : v∈T) : ∀ i,0<v i := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    exact pos k hk
  have tlarge (v : Fin 5→ℕ) (hv : v∈T) :
      D≤8*((v 0*v 1*v 2:ℕ):ℝ)*(v 3:ℝ)^3*(v 4:ℝ) := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have h := large k hk
    rw [k.coordinates_size] at h
    exact_mod_cast h
  have dp (v : Fin 5→ℕ) (hv : v∈T) : 0<denominator v := by
    have h0 : (0:ℝ)<v 0 := by exact_mod_cast tpos v hv 0
    have h1 : (0:ℝ)<v 1 := by exact_mod_cast tpos v hv 1
    have h2 : (0:ℝ)<v 2 := by exact_mod_cast tpos v hv 2
    have h3 : (0:ℝ)<v 3 := by exact_mod_cast tpos v hv 3
    have h4 : (0:ℝ)<v 4 := by exact_mod_cast tpos v hv 4
    dsimp [denominator]
    push_cast
    positivity
  have fiberSum (v : Fin 5→ℕ) :
      (∑ k∈K.filter (fun k => k.coordinates=v),(1:ℝ)/(k.weight:ℝ))=
        ((K.filter (fun k => k.coordinates=v)).card:ℝ)/denominator v := by
    calc
      _ = ∑ _k∈K.filter (fun k => k.coordinates=v),(1:ℝ)/denominator v := by
        apply Finset.sum_congr rfl
        intro k hk
        have eq := (Finset.mem_filter.mp hk).2
        have weq : (k.weight:ℝ)=denominator v := by
          rw [k.coordinates_weight,eq]
          dsimp [denominator]
          push_cast
          ring
        rw [weq]
      _ = _ := by simp [div_eq_mul_inv]
  have fiberBound (v : Fin 5→ℕ) (hv : v∈T) :
      ((K.filter (fun k => k.coordinates=v)).card:ℝ)/denominator v≤
        A*((v 4:ℝ)^(ε/2)/denominator v) := by
    have card : ((K.filter (fun k => k.coordinates=v)).card:ℝ)≤(sumTwoSquares (v 4)).card := by
      exact_mod_cast triangle_coordinates_fiber_card K v
    have h := card.trans (representations (v 4) (Nat.ne_of_gt (tpos v hv 4)))
    have d := div_le_div_of_nonneg_right h (dp v hv).le
    simpa [mul_div_assoc] using d
  calc
    (∑ k∈K,(1:ℝ)/(k.weight:ℝ)) =
        ∑ v∈T,((K.filter (fun k => k.coordinates=v)).card:ℝ)/denominator v := by
      rw [← Finset.sum_fiberwise_of_maps_to (s:=K) (t:=T) (g:=TriangleKey.coordinates)
        (fun k hk => Finset.mem_image_of_mem _ hk)]
      exact Finset.sum_congr rfl (fun v _ => fiberSum v)
    _ ≤ ∑ v∈T,A*((v 4:ℝ)^(ε/2)/denominator v) := Finset.sum_le_sum fiberBound
    _ = A*(∑ v∈T,(v 4:ℝ)^(ε/2)/denominator v) := (Finset.mul_sum _ _ _).symm
    _ ≤ A*(B*D^(-1+ε)) := mul_le_mul_of_nonneg_left (tail D d1 T tpos tlarge) ap.le
    _ = _ := by ring

end
end NoFourCircle.Arithmetic
