import NoFourOnACircleV3_3_ArithmeticAreaCommon
import NoFourOnACircleV3_3_ArithmeticGaussianFractions

/-! # Counting radial primitive points with an area modulus

Angular separation replaces a lattice-basis construction.  On each of four
dominant-coordinate charts, the slope ranges over [-1,1].  The determinant
modulus separates distinct slopes; taking their scaled integer floors gives
an elementary interval count.
-/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

private theorem separated_rational_count {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℚ) (L : ℚ) (lp : 0 ≤ L)
    (bounds : ∀ z ∈ S, 0 ≤ f z ∧ f z ≤ L)
    (separated : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 ≤ |f z - f w|) :
    (S.card:ℚ) ≤ L + 1 := by
  have fl : (0:ℤ) ≤ ⌊L⌋ := Int.floor_nonneg.mpr lp
  have inj : Set.InjOn (fun z => ⌊f z⌋) (S : Set α) := by
    intro z hz w hw eq
    by_contra ne
    have a := Int.floor_le (f z)
    have b := Int.lt_floor_add_one (f z)
    have c := Int.floor_le (f w)
    have d := Int.lt_floor_add_one (f w)
    dsimp only at eq
    rw [eq] at a b
    have small : |f z - f w| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (separated z hz w hw ne).not_gt small
  have card := Finset.card_le_card_of_injOn (fun z => ⌊f z⌋) (t:=Finset.Icc 0 ⌊L⌋)
    (fun z hz => Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (bounds z hz).1,
      Int.floor_mono (bounds z hz).2⟩) inj
  rw [Int.card_Icc,sub_zero] at card
  have ci : (S.card:ℤ) ≤ ⌊L⌋+1 := by
    simpa only [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ ⌊L⌋+1)] using Int.ofNat_le.mpr card
  have cq : (S.card:ℚ) ≤ (⌊L⌋:ℚ)+1 := by exact_mod_cast ci
  exact cq.trans (add_le_add (Int.floor_le L) le_rfl)

/-- A single slope chart has at most `4 X / m + 1` points. -/
theorem slope_chart_count {α : Type*} [DecidableEq α]
    (S : Finset α) (x y : α → ℤ) (X m : ℕ) (mp : 0 < m)
    (chart : ∀ z ∈ S, 0 < x z ∧ -x z ≤ y z ∧ y z ≤ x z)
    (norm : ∀ z ∈ S, (x z)^2+(y z)^2 ≤ (X:ℤ))
    (area : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      (m:ℤ) ≤ 2 * |x z*y w-x w*y z|) :
    (S.card:ℚ) ≤ 4 * X / m + 1 := by
  have mq : (0:ℚ) < m := by exact_mod_cast mp
  let f := fun z => (2*X/m:ℚ)*((y z:ℚ)/x z+1)
  apply separated_rational_count S f (4*X/m) (by positivity)
  · intro z hz
    have xp : (0:ℚ) < x z := by exact_mod_cast (chart z hz).1
    have yl : -(x z:ℚ) ≤ y z := by exact_mod_cast (chart z hz).2.1
    have yu : (y z:ℚ) ≤ x z := by exact_mod_cast (chart z hz).2.2
    have lo : (-1:ℚ) ≤ (y z:ℚ)/x z := (le_div_iff₀ xp).mpr (by simpa using yl)
    have hi : (y z:ℚ)/x z ≤ 1 := (div_le_iff₀ xp).mpr (by simpa using yu)
    have scale : (0:ℚ) ≤ 2*X/m := by positivity
    constructor
    · exact mul_nonneg scale (by linarith)
    · dsimp only [f]
      calc
        _ ≤ (2*X/m:ℚ)*2 := mul_le_mul_of_nonneg_left (by linarith : (y z:ℚ)/x z+1≤2) scale
        _ = _ := by ring
  · intro z hz w hw ne
    have xp : (0:ℚ) < x z := by exact_mod_cast (chart z hz).1
    have wp : (0:ℚ) < x w := by exact_mod_cast (chart w hw).1
    have xn : (x z:ℚ)^2+(y z:ℚ)^2 ≤ X := by exact_mod_cast norm z hz
    have wn : (x w:ℚ)^2+(y w:ℚ)^2 ≤ X := by exact_mod_cast norm w hw
    have product_le : (x z:ℚ)*x w ≤ X := by nlinarith [sq_nonneg (y z:ℚ),sq_nonneg (y w:ℚ),sq_nonneg ((x z:ℚ)-x w)]
    have det : (m:ℚ) ≤ 2*|((x z:ℚ)*y w-(x w:ℚ)*y z)| := by exact_mod_cast area z hz w hw ne
    have eq : (x z:ℚ)*x w*(f z-f w) = (2*X/m:ℚ)*((x w:ℚ)*y z-(x z:ℚ)*y w) := by
      dsimp only [f]
      field_simp
      ring
    have abs_eq := congrArg abs eq
    simp only [abs_mul,abs_of_pos xp,abs_of_pos wp,abs_of_nonneg (show (0:ℚ)≤2*X/m by positivity),
      abs_sub_comm ((x w:ℚ)*y z) ((x z:ℚ)*y w)] at abs_eq
    have lower : (X:ℚ) ≤ (2*X/m:ℚ)*|((x z:ℚ)*y w-(x w:ℚ)*y z)| := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ mq).mpr
      nlinarith [show (0:ℚ)≤X by positivity]
    rw [←abs_eq] at lower
    by_contra small
    have h : (x z:ℚ)*x w*|f z-f w| < (x z:ℚ)*x w := by
      simpa using mul_lt_mul_of_pos_left (lt_of_not_ge small) (mul_pos xp wp)
    linarith

private def slopeCoordinates (i : Fin 4) (z : GaussianInt) : ℤ × ℤ :=
  ![(z.re,z.im),(-z.re,z.im),(z.im,z.re),(-z.im,z.re)] i

private theorem slopeCoordinates_norm (i : Fin 4) (z : GaussianInt) :
    (slopeCoordinates i z).1^2+(slopeCoordinates i z).2^2 = z.norm := by
  fin_cases i <;> simp [slopeCoordinates,Zsqrtd.norm] <;> ring

private theorem slopeCoordinates_negative (i : Fin 4) (z : GaussianInt) :
    (slopeCoordinates i (-z)).1 = -(slopeCoordinates i z).1 := by
  fin_cases i <;> simp [slopeCoordinates]

private theorem slopeCoordinates_area (i : Fin 4) (z w : GaussianInt) :
    |(slopeCoordinates i z).1*(slopeCoordinates i w).2-
      (slopeCoordinates i w).1*(slopeCoordinates i z).2| = |gaussianArea z w| := by
  fin_cases i
  · rfl
  · dsimp [slopeCoordinates,gaussianArea]
    rw [show -z.re*w.im- -w.re*z.im = -(z.re*w.im-w.re*z.im) by ring,abs_neg]
  · dsimp [slopeCoordinates,gaussianArea]
    rw [show z.im*w.re-w.im*z.re = -(z.re*w.im-w.re*z.im) by ring,abs_neg]
  · dsimp [slopeCoordinates,gaussianArea]
    congr 1; ring

private theorem slopeCoordinates_cover (z : GaussianInt) (nz : z ≠ 0) :
    ∃ i : Fin 4, 0 < (slopeCoordinates i z).1 ∧
      -(slopeCoordinates i z).1 ≤ (slopeCoordinates i z).2 ∧
      (slopeCoordinates i z).2 ≤ (slopeCoordinates i z).1 := by
  by_cases h : |z.im| ≤ |z.re|
  · have xn : z.re ≠ 0 := by
      intro eq
      have yn : z.im = 0 := abs_nonpos_iff.mp (by simpa [eq] using h)
      exact nz (Zsqrtd.ext eq yn)
    by_cases xp : 0 < z.re
    · refine ⟨0,xp,?_⟩
      simpa only [abs_of_pos xp] using abs_le.mp h
    · have xp : z.re < 0 := lt_of_le_of_ne (le_of_not_gt xp) xn
      refine ⟨1,by simpa [slopeCoordinates] using neg_pos.mpr xp,?_⟩
      change - -z.re ≤ z.im ∧ z.im ≤ -z.re
      simpa only [abs_of_neg xp] using abs_le.mp h
  · have h : |z.re| ≤ |z.im| := (lt_of_not_ge h).le
    have yn : z.im ≠ 0 := by
      intro eq
      have xn : z.re = 0 := abs_nonpos_iff.mp (by simpa [eq] using h)
      exact nz (Zsqrtd.ext xn eq)
    by_cases yp : 0 < z.im
    · refine ⟨2,yp,?_⟩
      simpa only [abs_of_pos yp] using abs_le.mp h
    · have yp : z.im < 0 := lt_of_le_of_ne (le_of_not_gt yp) yn
      refine ⟨3,by simpa [slopeCoordinates] using neg_pos.mpr yp,?_⟩
      change - -z.im ≤ z.re ∧ z.re ≤ -z.im
      simpa only [abs_of_neg yp] using abs_le.mp h

/-- Uniform HK6 counting from an area modulus and radial rigidity.
The points need not have coprime ordinary coordinates. -/
theorem radial_modular_gaussian_count (S : Finset GaussianInt) (X m : ℕ) (mp : 0 < m)
    (norm : ∀ z ∈ S, gaussianNorm z ≤ X)
    (modulus : ∀ z ∈ S, ∀ w ∈ S, (m:ℤ) ∣ 2*gaussianArea z w)
    (radial : ∀ z ∈ S, ∀ w ∈ S, gaussianArea z w = 0 → z = w ∨ z = -w) :
    (S.card:ℚ) ≤ 16 * X / m + 4 := by
  classical
  by_cases zero : (0:GaussianInt) ∈ S
  · have sub : S ⊆ {0} := by
      intro z hz
      obtain eq | eq := radial z hz 0 zero (by simp [gaussianArea])
      · simpa using eq
      · simpa using eq
    have count : S.card ≤ 1 := by simpa using Finset.card_le_card sub
    have cq : (S.card:ℚ) ≤ 1 := by exact_mod_cast count
    have pos : (0:ℚ) ≤ 16*X/m := by positivity
    linarith
  let T := fun i : Fin 4 => S.filter (fun z => 0 < (slopeCoordinates i z).1 ∧
    -(slopeCoordinates i z).1 ≤ (slopeCoordinates i z).2 ∧
    (slopeCoordinates i z).2 ≤ (slopeCoordinates i z).1)
  have cover : S ⊆ Finset.univ.biUnion T := by
    intro z hz
    obtain ⟨i,hi⟩ := slopeCoordinates_cover z (fun eq => zero (eq ▸ hz))
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_filter.mpr ⟨hz,hi⟩⟩
  have each (i : Fin 4) : ((T i).card:ℚ) ≤ 4*X/m+1 := by
    apply slope_chart_count (T i) (fun z => (slopeCoordinates i z).1)
      (fun z => (slopeCoordinates i z).2) X m mp
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · intro z hz
      rw [slopeCoordinates_norm]
      have h := norm z (Finset.mem_filter.mp hz).1
      have hn : (gaussianNorm z:ℤ) = z.norm := GaussianInt.abs_natCast_norm z
      exact hn ▸ (show (gaussianNorm z:ℤ) ≤ X by exact_mod_cast h)
    · intro z hz w hw ne
      have hzs := (Finset.mem_filter.mp hz).1
      have hws := (Finset.mem_filter.mp hw).1
      have an : gaussianArea z w ≠ 0 := by
        intro eq
        obtain eq | eq := radial z hzs w hws eq
        · exact ne eq
        · have neg := congrArg (fun z => (slopeCoordinates i z).1) eq
          dsimp only at neg
          rw [slopeCoordinates_negative] at neg
          have zp := (Finset.mem_filter.mp hz).2.1
          have wp := (Finset.mem_filter.mp hw).2.1
          omega
      have dv : m ∣ (2*gaussianArea z w).natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (modulus z hzs w hws)
      have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) an)) dv
      rw [slopeCoordinates_area]
      have cast : (m:ℤ) ≤ |2*gaussianArea z w| := by
        have cast' : (m:ℤ) ≤ ((2*gaussianArea z w).natAbs:ℤ) := by exact_mod_cast bound
        simpa only [Int.natCast_natAbs] using cast' 
      simpa only [abs_mul,show |(2:ℤ)|=2 by norm_num] using cast
  have cards : S.card ≤ ∑ i : Fin 4, (T i).card :=
    (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
  have cast : (S.card:ℚ) ≤ ∑ i : Fin 4, ((T i).card:ℚ) := by exact_mod_cast cards
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => each i)
  have constant : (∑ _i : Fin 4, (4*X/m+1:ℚ)) = 16*X/m+4 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact cast.trans (sum.trans_eq constant)

/-- One invertible coefficient in the Gaussian congruence forces the
ordinary modulus to divide twice every oriented area. -/
theorem antilinear_congruence_area_dvd (m : ℕ) (A B z w : GaussianInt)
    (cop : IsCoprime A (m:GaussianInt))
    (hz : (m:GaussianInt) ∣ A*z+B*star z)
    (hw : (m:GaussianInt) ∣ A*w+B*star w) :
    (m:ℤ) ∣ 2*gaussianArea z w := by
  have dv : (m:GaussianInt) ∣ star z*w-z*star w := by
    apply cop.symm.dvd_of_dvd_mul_left
    obtain ⟨s,hs⟩ := hz
    obtain ⟨t,ht⟩ := hw
    refine ⟨star z*t-star w*s,?_⟩
    linear_combination star z*ht-star w*hs
  rw [gaussian_area_identity] at dv
  obtain ⟨v,hv⟩ := dv
  exact ⟨v.im,by simpa using congrArg Zsqrtd.im hv⟩

/-- A directly usable counting form for the actual tau congruence. -/
theorem antilinear_radial_gaussian_count (S : Finset GaussianInt) (X m : ℕ) (mp : 0 < m)
    (A B : GaussianInt) (cop : IsCoprime A (m:GaussianInt))
    (congruence : ∀ z ∈ S, (m:GaussianInt) ∣ A*z+B*star z)
    (norm : ∀ z ∈ S, gaussianNorm z ≤ X)
    (radial : ∀ z ∈ S, ∀ w ∈ S, gaussianArea z w = 0 → z = w ∨ z = -w) :
    (S.card:ℚ) ≤ 16 * X / m + 4 :=
  radial_modular_gaussian_count S X m mp norm
    (fun z hz w hw => antilinear_congruence_area_dvd m A B z w cop (congruence z hz) (congruence w hw)) radial

end
end NoFourCircle.Arithmetic
