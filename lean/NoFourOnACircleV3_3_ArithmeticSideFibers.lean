import NoFourOnACircleV3_3_ArithmeticSideParameters

/-! # Actual side-parameter fibres with six core factors fixed -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

/-- The actual normalized HK parameter fibre obeys the divisor and
logarithmic count. All equations and coprimality are supplied by `Good`. -/
theorem fixed_core_side_count (T : Finset SideParameters) (c : Fin 6 → ℕ) (D : ℕ)
    (good : ∀ v ∈ T, Good v) (fixed : ∀ v ∈ T, core v=c)
    (upper : ∀ v ∈ T, area v 4 ≤ 2*D)
    (nonsym : ∀ v ∈ T, area v 2 ≠ area v 1 ∧ area v 2 ≠ area v 3) :
    T.card*(c 2*c 4) ≤ 2*(coreDet c).natAbs.divisors.card*
      ((2*D/(c 0*c 4)).log2+1)*(64*(2*D/(c 0*c 4))+4*(c 2*c 4)) := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨v,hv⟩ := ne
    have gv := good v hv
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := (core_eq_iff v c).mp (fixed v hv)
    have p0 : 0 < c 0 := c0 ▸ gv.1 0
    have p2 : 0 < c 2 := c2 ▸ gv.1 2
    have p4 : 0 < c 4 := c4 ▸ gv.1 9
    have cp : (c 3*c 5).Coprime (c 2*c 4) := by
      rw [←c3,←c5,←c2,←c4]
      apply Nat.Coprime.mul_left
      all_goals apply Nat.Coprime.mul_right
      all_goals exact gv.2.1 _ _ (by decide) (by decide)
    have H : (((c 0*c 4:ℕ):ℤ)*((c 2*c 4:ℕ):ℤ)-
        ((c 1*c 5:ℕ):ℤ)*((c 3*c 5:ℕ):ℤ))=coreDet c := by
      dsimp [coreDet]; ring
    have hn : coreDet c ≠ 0 := by
      obtain ⟨a,an,ad,hn,_⟩ := elimination v gv (nonsym v hv).1 (nonsym v hv).2
      simpa only [fixed v hv] using hn
    let S := T.image sides
    have injective : Set.InjOn sides (T : Set SideParameters) := by
      intro x hx y hy eq
      exact ext_of_core_sides (good y hy).1 (good x hx).2.2 (good y hy).2.2
        ((fixed x hx).trans (fixed y hy).symm) eq
    have count := side_equations_divisor_count S (c 0*c 4) (c 1*c 5) (c 3*c 5) (c 2*c 4)
      (2*D/(c 0*c 4)) (Nat.mul_pos p2 p4) cp (H.symm ▸ hn)
      (by
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact (good x hx).2.1 5 6 (by decide) (by decide))
      (by
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact ⟨(good x hx).1 5,(good x hx).1 6⟩)
      (by
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        have bound := (area_le_total x (good x hx).2.2 0).trans (upper x hx)
        obtain ⟨x0,_,_,_,x9,_⟩ := (core_eq_iff x c).mp (fixed x hx)
        change x 0*x 5*x 6*x 9 ≤ 2*D at bound
        rw [x0,x9] at bound
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos p0 p4)).mpr
        change x 5*x 6*(c 0*c 4) ≤ 2*D
        nlinarith only [bound])
      (by
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨a,an,ad,_,first,second⟩ := elimination x (good x hx) (nonsym x hx).1 (nonsym x hx).2
        rw [fixed x hx] at ad
        obtain ⟨x0,x1,x2,x3,x9,x10⟩ := (core_eq_iff x c).mp (fixed x hx)
        simp only [x0,x1,x2,x3,x9,x10] at first second
        exact ⟨a,an,H.symm ▸ ad,first,second⟩)
    rw [H] at count
    change (T.image sides).card*(c 2*c 4) ≤ _ at count
    rw [Finset.card_image_iff.mpr injective] at count
    exact count
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,zero_mul]
    exact Nat.zero_le _

/-- Multiplying out the rectangle denominator leaves one symmetric core
product. This finite estimate precedes all subpower estimates. -/
theorem fixed_core_weight_bound (T : Finset SideParameters) (c : Fin 6 → ℕ) (D : ℕ) (dp : 0 < D)
    (good : ∀ v ∈ T, Good v) (fixed : ∀ v ∈ T, core v=c)
    (range : ∀ v ∈ T, D ≤ area v 4 ∧ area v 4 ≤ 2*D)
    (nonsym : ∀ v ∈ T, area v 2 ≠ area v 1 ∧ area v 2 ≠ area v 3) :
    (∑ v∈T,weight v) ≤
      2*(coreDet c).natAbs.divisors.card*((2*D).log2+1:ℝ)*
        (128*D+4*((c 0:ℝ)*c 2*(c 4:ℝ)^2)) /
        ((D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5) := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨v,hv⟩ := ne
    have gv := good v hv
    have cp (i : Fin 6) : 0 < c i := by
      rw [←fixed v hv]
      fin_cases i
      · exact gv.1 0
      · exact gv.1 1
      · exact gv.1 2
      · exact gv.1 3
      · exact gv.1 9
      · exact gv.1 10
    have cr (i : Fin 6) : (0:ℝ) < c i := by exact_mod_cast cp i
    have dr : (0:ℝ) < D := by exact_mod_cast dp
    have cr0 := cr 0; have cr1 := cr 1; have cr2 := cr 2
    have cr3 := cr 3; have cr4 := cr 4; have cr5 := cr 5
    let K := c 0*c 2*(c 4)^2
    let P := 2*D/(c 0*c 4)
    let tau := (coreDet c).natAbs.divisors.card
    have raw := fixed_core_side_count T c D good fixed (fun x hx => (range x hx).2) nonsym
    have cardK : T.card*K ≤ 2*tau*((2*D).log2+1)*(128*D+4*K) := by
      have divBound : P*(c 0*c 4) ≤ 2*D := Nat.div_mul_le_self _ _
      have logBound : P.log2+1 ≤ (2*D).log2+1 := by
        apply Nat.add_le_add_right
        simp only [Nat.log2_eq_log_two]
        exact Nat.log_mono_right (Nat.div_le_self _ _)
      calc
        T.card*K = T.card*(c 2*c 4)*(c 0*c 4) := by dsimp only [K]; ring
        _ ≤ (2*tau*(P.log2+1)*(64*P+4*(c 2*c 4)))*(c 0*c 4) := Nat.mul_le_mul_right _ raw
        _ = (2*tau*(P.log2+1))*(64*(P*(c 0*c 4))+4*K) := by dsimp only [K]; ring
        _ ≤ (2*tau*(P.log2+1))*(128*D+4*K) := Nat.mul_le_mul_left _ (by nlinarith only [divBound])
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ logBound)
    have each (x) (hx : x ∈ T) : weight x ≤ (c 4:ℝ)/((D:ℝ)*c 1*c 3*c 5) := by
      obtain ⟨_,x1,_,x3,x9,x10⟩ := (core_eq_iff x c).mp (fixed x hx)
      have xp : (0:ℝ) < x 4 := by exact_mod_cast (good x hx).1 4
      have low : (D:ℝ) ≤ (x 4:ℝ)*c 4*c 5 := by
        have h := (range x hx).1
        change D ≤ x 4*x 9*x 10 at h
        rw [x9,x10] at h
        exact_mod_cast h
      change 1/((x 1:ℝ)*x 3*x 4*(x 10:ℝ)^2) ≤ _
      rw [x1,x3,x10]
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(c 1:ℝ)*c 3*x 4*(c 5:ℝ)^2)
        (by positivity : (0:ℝ)<(D:ℝ)*c 1*c 3*c 5)).mpr
      have h := mul_le_mul_of_nonneg_right low (show (0:ℝ)≤(c 1:ℝ)*c 3*c 5 by positivity)
      nlinarith only [h]
    have counts : (∑ x∈T,weight x) ≤ (T.card:ℝ)*((c 4:ℝ)/((D:ℝ)*c 1*c 3*c 5)) := by
      calc
        _ ≤ ∑ _x∈T,(c 4:ℝ)/((D:ℝ)*c 1*c 3*c 5) := Finset.sum_le_sum each
        _ = _ := by simp
    have eq : (T.card:ℝ)*((c 4:ℝ)/((D:ℝ)*c 1*c 3*c 5)) =
        ((T.card*K:ℕ):ℝ)/((D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5) := by
      dsimp only [K]
      push_cast
      field_simp
    rw [eq] at counts
    apply counts.trans
    apply (div_le_div_iff_of_pos_right (show (0:ℝ)<(D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5 by positivity)).mpr
    exact_mod_cast cardK
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
    positivity

end
end NoFourCircle.Arithmetic
