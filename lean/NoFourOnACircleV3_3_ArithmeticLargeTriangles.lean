import NoFourOnACircleV3_3_ArithmeticTail

/-! # Large-common-factor triangles: a diameter counting bound

This is the large-denominator tail needed in the cyclic-quadrilateral count.
The proof uses only chord bounds, the primitive Gaussian congruence count,
and a convergent Rankin sum. No circumradius assumption occurs.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- A finite family of normalized integer triangles with large common
Cramer factor has a uniform power-decaying tail. -/
theorem large_common_factor_triangles {ε : ℝ} (ep : 0<ε) (e1 : ε<1) :
    ∃ C : ℝ,0<C ∧ ∀ (R : ℕ) (D : ℝ),1≤D → ∀ S : Finset GaussianPair,
      (∀ w∈S,gaussianArea w.1 w.2≠0) →
      (∀ w∈S,gaussianNorm w.1≤R^2 ∧ gaussianNorm (w.2-w.1)≤R^2) →
      (∀ w∈S,D≤(gaussianTriangleCommon w.1 w.2:ℝ)) →
      (S.card:ℝ)≤C*(R:ℝ)^4*D^(-1+ε) := by
  classical
  obtain ⟨C,cp,tail⟩ := triangle_key_weight_tail ep e1
  refine ⟨46660*C,mul_pos (by norm_num) cp,fun R D d1 S noncollinear bounds large => ?_⟩
  let ι := {w : GaussianPair // w∈S}
  let T : Finset ι := Finset.univ
  let p : ι → GaussianInt := fun w => w.val.1
  let q : ι → GaussianInt := fun w => w.val.2
  let data : ∀ w:ι,TriangleData (p w) (q w) := fun w =>
    triangleData w.val.1 w.val.2 (noncollinear w.val w.property)
  let key : ι → TriangleKey := fun w => (data w).key
  let K : Finset TriangleKey := T.image key
  have injective : Function.Injective (fun w:ι => (p w,q w)) := by
    intro x y eq
    exact Subtype.ext eq
  have baseBounds : ∀ w∈T,gaussianNorm (p w)≤R^2 ∧ gaussianNorm (q w-p w)≤R^2 :=
    fun w _ => bounds w.val w.property
  have positive (k : TriangleKey) (hk : k∈K) : 0<(k.weight:ℝ) := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hk
    exact_mod_cast (data w).key_weight_pos
  have coords (k : TriangleKey) (hk : k∈K) : ∀ i:Fin 5,0<k.coordinates i := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hk
    exact (data w).coordinates_pos
  have keysLarge (k : TriangleKey) (hk : k∈K) :
      D≤(8*k.c₁*k.c₂*k.c₃*gaussianContent k.δ*gaussianNorm k.δ:ℕ) := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hk
    have dpos := gaussianContent_pos (data w).δ (data w).δ_ne
    have npos : 0<gaussianNorm (data w).δ :=
      Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr (data w).δ_ne)
    have total : 0<8*(data w).c₁*(data w).c₂*(data w).c₃*
        gaussianContent (data w).δ*gaussianNorm (data w).δ := by
      have c₁ := (data w).c₁_pos
      have c₂ := (data w).c₂_pos
      have c₃ := (data w).c₃_pos
      positivity
    have le := Nat.le_of_dvd total (data w).common_dvd
    exact (large w.val w.property).trans (by exact_mod_cast le)
  have fiberBound (k : TriangleKey) (hk : k∈K) :
      ((T.filter (fun w => key w=k)).card:ℝ)≤(46660*(R:ℝ)^4)*(1/(k.weight:ℝ)) := by
    have h := triangle_parameter_fiber_count T p q injective data R baseBounds k
    have realBound : ((T.filter (fun w => key w=k)).card:ℝ)*(k.weight:ℝ)≤46660*(R:ℝ)^4 := by
      exact_mod_cast h
    have divided := (le_div_iff₀ (positive k hk)).mpr realBound
    simpa [div_eq_mul_inv] using divided
  have partition : (S.card:ℝ)=∑ k∈K,((T.filter (fun w => key w=k)).card:ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (s:=T) (t:=K) (f:=key)
      (fun w hw => Finset.mem_image_of_mem _ hw)
    have eq : T.card=S.card := by simp [T,ι]
    rw [eq] at h
    exact_mod_cast h
  calc
    (S.card:ℝ)=∑ k∈K,((T.filter (fun w => key w=k)).card:ℝ) := partition
    _ ≤ ∑ k∈K,(46660*(R:ℝ)^4)*(1/(k.weight:ℝ)) := Finset.sum_le_sum fiberBound
    _ = (46660*(R:ℝ)^4)*(∑ k∈K,1/(k.weight:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (46660*(R:ℝ)^4)*(C*D^(-1+ε)) :=
      mul_le_mul_of_nonneg_left (tail D d1 K coords keysLarge) (by positivity)
    _ = _ := by ring

end
end NoFourCircle.Arithmetic
