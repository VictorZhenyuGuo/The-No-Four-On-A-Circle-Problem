import NoFourOnACircleV3_3_ArithmeticCyclicIdentities

/-! # Normalized raw areas divide the triangle common factor

The same circle has proportional Cramer numerators for every pair of
nonzero vertices.  Their cross products, followed by elementary gcd
cancellation, connect normalized triangle areas to the common factors
already used in the large-triangle count.
-/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- A useful three-integer gcd cancellation, independent of geometry. -/
theorem div_gcd_three_dvd {Q R S A : ℕ} (qp : 0 < Q)
    (qr : Q ∣ A * R) (qs : Q ∣ A * S) :
    Q / Nat.gcd Q (Nat.gcd R S) ∣ A := by
  let g := Nat.gcd Q (Nat.gcd R S)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ qp
  have common : Q ∣ A * g := by
    rw [show A*g=Nat.gcd (A*Q) (Nat.gcd (A*R) (A*S)) by
      simp only [Nat.gcd_mul_left,g]]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (Nat.dvd_gcd qr qs)
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left Q (Nat.gcd R S)),mul_comm g A]
  exact common

/-- Proportionality of the two Cramer numerator vectors, with a shared
first endpoint.  This identity is valid even when one area vanishes. -/
theorem cyclic_numerator_cross_first (p q r : GaussianInt) (cyclic : GaussianCyclic p q r) :
    (gaussianArea p q:GaussianInt) * gaussianCircleNumerator p r =
      (gaussianArea p r:GaussianInt) * gaussianCircleNumerator p q := by
  have h := cyclic_area_norm p q r cyclic
  apply Zsqrtd.ext
  all_goals simp [gaussianArea,gaussianCircleNumerator,Zsqrtd.norm] at *
  · linear_combination -p.im*h
  · linear_combination p.re*h

/-- The same proportionality for the other endpoint pair. -/
theorem cyclic_numerator_cross_second (p q r : GaussianInt) (cyclic : GaussianCyclic p q r) :
    (gaussianArea p q:GaussianInt) * gaussianCircleNumerator q r =
      (gaussianArea q r:GaussianInt) * gaussianCircleNumerator p q := by
  have h := cyclic_area_norm p q r cyclic
  apply Zsqrtd.ext
  all_goals simp [gaussianArea,gaussianCircleNumerator,Zsqrtd.norm] at *
  · linear_combination -q.im*h
  · linear_combination q.re*h

/-- The common positive divisor of the three raw triangle areas at zero. -/
def rawAreaGcd (p q r : GaussianInt) : ℕ :=
  Nat.gcd (gaussianArea p q).natAbs
    (Nat.gcd (gaussianArea p r).natAbs (gaussianArea q r).natAbs)

/-- Every normalized raw area is a divisor of the corresponding triangle's
common center numerator.  This is the bridge from actual cyclic vertices
to the normalized area parameters in the small-denominator argument. -/
theorem normalized_area_dvd_triangleCommon (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (area : gaussianArea p q ≠ 0) :
    (gaussianArea p q).natAbs / rawAreaGcd p q r ∣ gaussianTriangleCommon p q := by
  let Q := (gaussianArea p q).natAbs
  let R := (gaussianArea p r).natAbs
  let S := (gaussianArea q r).natAbs
  let N := gaussianCircleNumerator p q
  have qp : 0 < Q := Int.natAbs_pos.mpr area
  have first := cyclic_numerator_cross_first p q r cyclic
  have second := cyclic_numerator_cross_second p q r cyclic
  have component (f : GaussianInt → ℤ) (mult : ∀ (a : ℤ) z, f ((a:GaussianInt)*z)=a*f z) :
      Q / rawAreaGcd p q r ∣ (f N).natAbs := by
    apply div_gcd_three_dvd qp
    · have eq := congrArg f first
      simp only [mult] at eq
      have dvd : gaussianArea p q ∣ f N * gaussianArea p r := by
        refine ⟨f (gaussianCircleNumerator p r),?_⟩
        linear_combination -eq
      simpa only [Int.natAbs_mul,Nat.mul_comm] using Int.natAbs_dvd_natAbs.mpr dvd
    · have eq := congrArg f second
      simp only [mult] at eq
      have dvd : gaussianArea p q ∣ f N * gaussianArea q r := by
        refine ⟨f (gaussianCircleNumerator q r),?_⟩
        linear_combination -eq
      simpa only [Int.natAbs_mul,Nat.mul_comm] using Int.natAbs_dvd_natAbs.mpr dvd
  have re := component Zsqrtd.re (by intros; simp)
  have im := component Zsqrtd.im (by intros; simp)
  have qa : Q / rawAreaGcd p q r ∣ Q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_gcd qa (Nat.dvd_gcd re im)

theorem gaussianArea_reverse (p q : GaussianInt) : gaussianArea q p = -gaussianArea p q := by
  dsimp [gaussianArea]; ring

theorem GaussianCyclic.swap_right {p q r : GaussianInt} (cyclic : GaussianCyclic p q r) :
    GaussianCyclic p r q := by
  obtain ⟨a,b,R,h⟩ := cyclic
  refine ⟨a,b,R,?_⟩
  intro z hz
  apply h z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  tauto

theorem GaussianCyclic.rotate {p q r : GaussianInt} (cyclic : GaussianCyclic p q r) :
    GaussianCyclic q r p := by
  obtain ⟨a,b,R,h⟩ := cyclic
  refine ⟨a,b,R,?_⟩
  intro z hz
  apply h z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  tauto

theorem rawAreaGcd_swap_right (p q r : GaussianInt) : rawAreaGcd p r q = rawAreaGcd p q r := by
  unfold rawAreaGcd
  rw [gaussianArea_reverse q r,Int.natAbs_neg]
  ac_rfl

theorem rawAreaGcd_rotate (p q r : GaussianInt) : rawAreaGcd q r p = rawAreaGcd p q r := by
  unfold rawAreaGcd
  rw [gaussianArea_reverse p q,gaussianArea_reverse p r,Int.natAbs_neg,Int.natAbs_neg]
  ac_rfl

/-- The same normalization works simultaneously for all three triangles
through the chosen zero vertex. -/
theorem normalized_three_areas_dvd (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : gaussianArea p q ≠ 0) (pr : gaussianArea p r ≠ 0) (qr : gaussianArea q r ≠ 0) :
    (gaussianArea p q).natAbs / rawAreaGcd p q r ∣ gaussianTriangleCommon p q ∧
    (gaussianArea p r).natAbs / rawAreaGcd p q r ∣ gaussianTriangleCommon p r ∧
    (gaussianArea q r).natAbs / rawAreaGcd p q r ∣ gaussianTriangleCommon q r := by
  refine ⟨normalized_area_dvd_triangleCommon p q r cyclic pq,?_,?_⟩
  · simpa only [rawAreaGcd_swap_right] using
      normalized_area_dvd_triangleCommon p r q cyclic.swap_right pr
  · simpa only [rawAreaGcd_rotate] using
      normalized_area_dvd_triangleCommon q r p cyclic.rotate qr

/-- Including the fourth triangle does not change the raw-area gcd. -/
theorem rawAreaGcd_dvd_fourth (p q r : GaussianInt) :
    rawAreaGcd p q r ∣ (fourthTriangleArea p q r).natAbs := by
  have pq : (rawAreaGcd p q r:ℤ) ∣ gaussianArea p q := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using Nat.gcd_dvd_left (gaussianArea p q).natAbs
      (Nat.gcd (gaussianArea p r).natAbs (gaussianArea q r).natAbs))
  have pr : (rawAreaGcd p q r:ℤ) ∣ gaussianArea p r := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using (Nat.gcd_dvd_right (gaussianArea p q).natAbs
      (Nat.gcd (gaussianArea p r).natAbs (gaussianArea q r).natAbs)).trans (Nat.gcd_dvd_left _ _))
  have qr : (rawAreaGcd p q r:ℤ) ∣ gaussianArea q r := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using (Nat.gcd_dvd_right (gaussianArea p q).natAbs
      (Nat.gcd (gaussianArea p r).natAbs (gaussianArea q r).natAbs)).trans (Nat.gcd_dvd_right _ _))
  have dvd : (rawAreaGcd p q r:ℤ) ∣ fourthTriangleArea p q r := by
    rw [fourthTriangleArea_eq]
    exact dvd_add (dvd_sub qr pr) pq
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd

theorem rawAreaGcd_eq_four (p q r : GaussianInt) :
    Nat.gcd (fourthTriangleArea p q r).natAbs (rawAreaGcd p q r) = rawAreaGcd p q r :=
  Nat.gcd_eq_right_iff_dvd.mpr (rawAreaGcd_dvd_fourth p q r)

/-- Changing the distinguished vertex preserves actual real concyclicity. -/
theorem GaussianCyclic.rebase {p q r : GaussianInt} (cyclic : GaussianCyclic p q r) :
    GaussianCyclic (q-p) (r-p) (-p) := by
  obtain ⟨a,b,R,h⟩ := cyclic
  have moved (z : GaussianInt) (hz : gaussianPoint z ∈ [origin,gaussianPoint p,gaussianPoint q,gaussianPoint r]) :
      EuclideanSemantics.OnRealCircle (a-p.re) (b-p.im) R (gaussianPoint (z-p)) := by
    have old := h (gaussianPoint z) hz
    dsimp [EuclideanSemantics.OnRealCircle,gaussianPoint] at old ⊢
    push_cast
    linear_combination old
  refine ⟨a-p.re,b-p.im,R,?_⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · simpa [gaussianPoint,origin] using moved p (by simp)
  · exact moved q (by simp)
  · exact moved r (by simp)
  · simpa [gaussianPoint,origin] using moved 0 (by simp [gaussianPoint,origin])

/-- A unimodular change of the three area minors leaves their gcd fixed. -/
theorem rawAreaGcd_rebase (p q r : GaussianInt) :
    rawAreaGcd (q-p) (r-p) (-p) = rawAreaGcd p q r := by
  have first : gaussianArea (q-p) (r-p) = fourthTriangleArea p q r := rfl
  have second : gaussianArea (q-p) (-p) = gaussianArea p q := by simp [gaussianArea]; ring
  have third : gaussianArea (r-p) (-p) = gaussianArea p r := by simp [gaussianArea]; ring
  change Nat.gcd _ (Nat.gcd _ _) = _
  rw [first,second,third]
  apply Nat.dvd_antisymm
  · let g := Nat.gcd (fourthTriangleArea p q r).natAbs
      (Nat.gcd (gaussianArea p q).natAbs (gaussianArea p r).natAbs)
    have df : (g:ℤ) ∣ fourthTriangleArea p q r := Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using Nat.gcd_dvd_left (fourthTriangleArea p q r).natAbs
        (Nat.gcd (gaussianArea p q).natAbs (gaussianArea p r).natAbs))
    have dq : (g:ℤ) ∣ gaussianArea p q := Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using (Nat.gcd_dvd_right (fourthTriangleArea p q r).natAbs
        (Nat.gcd (gaussianArea p q).natAbs (gaussianArea p r).natAbs)).trans (Nat.gcd_dvd_left _ _))
    have dr : (g:ℤ) ∣ gaussianArea p r := Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using (Nat.gcd_dvd_right (fourthTriangleArea p q r).natAbs
        (Nat.gcd (gaussianArea p q).natAbs (gaussianArea p r).natAbs)).trans (Nat.gcd_dvd_right _ _))
    have ds : (g:ℤ) ∣ gaussianArea q r := by
      have eq : gaussianArea q r = fourthTriangleArea p q r + gaussianArea p r - gaussianArea p q := by
        rw [fourthTriangleArea_eq]; ring
      rw [eq]
      exact dvd_sub (dvd_add df dr) dq
    apply Nat.dvd_gcd
    · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dq
    · apply Nat.dvd_gcd
      · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dr
      · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ds
  · apply Nat.dvd_gcd (rawAreaGcd_dvd_fourth p q r)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))

/-- The fourth normalized triangle area divides the common numerator
factor for the triangle based at the first nonzero vertex. -/
theorem normalized_fourth_area_dvd (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (fourth : fourthTriangleArea p q r ≠ 0) :
    (fourthTriangleArea p q r).natAbs / rawAreaGcd p q r ∣ gaussianTriangleCommon (q-p) (r-p) := by
  simpa only [rawAreaGcd_rebase] using
    normalized_area_dvd_triangleCommon (q-p) (r-p) (-p) cyclic.rebase fourth

end
end NoFourCircle.Arithmetic
