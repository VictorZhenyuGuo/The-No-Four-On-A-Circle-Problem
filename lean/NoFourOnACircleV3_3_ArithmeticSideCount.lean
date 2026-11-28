import NoFourOnACircleV3_3_ArithmeticTauCount
import Mathlib.Data.Nat.Log

/-! # Primitive side-factor pairs in modular rectangles

This is the finite rectangle count used in HK Lemma 7.  An anisotropic
integer scaling reduces rectangles to the angular packing theorem.
-/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- Positive coprime pairs determine their rational slope uniquely. -/
theorem primitive_positive_pair_rigid (x y u v : ℕ) (up : 0 < u)
    (xy : x.Coprime y) (uv : u.Coprime v) (cross : x*v=u*y) : x=u ∧ y=v := by
  have xu : x ∣ u := xy.dvd_of_dvd_mul_right ⟨v,cross.symm⟩
  have ux : u ∣ x := uv.dvd_of_dvd_mul_right ⟨y,cross⟩
  have eq : x = u := Nat.dvd_antisymm xu ux
  refine ⟨eq,?_⟩
  rw [eq] at cross
  exact (Nat.eq_of_mul_eq_mul_left up cross).symm

/-- A linear congruence with an invertible coefficient imposes a
modulus on every determinant of two solutions. -/
theorem integer_linear_congruence_area_dvd (a b m x y u v : ℤ)
    (cop : IsCoprime b m) (first : m ∣ a*x-b*y) (second : m ∣ a*u-b*v) :
    m ∣ x*v-u*y := by
  apply cop.symm.dvd_of_dvd_mul_left
  obtain ⟨s,hs⟩ := first
  obtain ⟨t,ht⟩ := second
  refine ⟨u*s-x*t,?_⟩
  linear_combination u*hs-x*ht

/-- The positive coprime solutions in a rectangle cost at most its area
per modulus, plus an absolute constant. -/
theorem primitive_congruence_box_count (S : Finset (ℕ × ℕ)) (U V m : ℕ)
    (up : 0 < U) (vp : 0 < V) (mp : 0 < m) (a b : ℤ) (cop : IsCoprime b (m:ℤ))
    (primitive : ∀ p ∈ S, p.1.Coprime p.2)
    (bounds : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
    (congruence : ∀ p ∈ S, (m:ℤ) ∣ a*p.1-b*p.2) :
    (S.card:ℚ) ≤ 32*U*V/m+4 := by
  classical
  let scale := fun p : ℕ × ℕ => (⟨(V*p.1:ℕ),(U*p.2:ℕ)⟩:GaussianInt)
  have injective : Function.Injective scale := by
    intro p q eq
    apply Prod.ext
    · apply Nat.eq_of_mul_eq_mul_left vp
      have h : ((V*p.1:ℕ):ℤ) = ((V*q.1:ℕ):ℤ) := congrArg Zsqrtd.re eq
      exact_mod_cast h
    · apply Nat.eq_of_mul_eq_mul_left up
      have h : ((U*p.2:ℕ):ℤ) = ((U*q.2:ℕ):ℤ) := congrArg Zsqrtd.im eq
      exact_mod_cast h
  have norm (z : GaussianInt) (hz : z ∈ S.image scale) : gaussianNorm z ≤ 2*(U*V)^2 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have info := bounds p hp
    have x : V*p.1 ≤ U*V := by nlinarith only [Nat.mul_le_mul_left V info.2.1]
    have y : U*p.2 ≤ U*V := Nat.mul_le_mul_left U info.2.2.2
    have sq : (V*p.1)^2+(U*p.2)^2 ≤ 2*(U*V)^2 := by
      nlinarith only [Nat.pow_le_pow_left x 2,Nat.pow_le_pow_left y 2]
    apply Int.ofNat_le.mp
    change ((scale p).norm.natAbs:ℤ) ≤ _
    rw [GaussianInt.abs_natCast_norm]
    dsimp [scale,Zsqrtd.norm]
    have sq' : (((V*p.1:ℕ):ℤ))^2+(((U*p.2:ℕ):ℤ))^2 ≤ ((2*(U*V)^2:ℕ):ℤ) := by exact_mod_cast sq
    push_cast at sq' ⊢
    nlinarith only [sq']
  have area (z) (hz : z ∈ S.image scale) (w) (hw : w ∈ S.image scale) :
      ((m*U*V:ℕ):ℤ) ∣ 2*gaussianArea z w := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨k,hk⟩ := integer_linear_congruence_area_dvd a b m p.1 p.2 q.1 q.2 cop
      (congruence p hp) (congruence q hq)
    refine ⟨2*k,?_⟩
    dsimp [scale,gaussianArea]
    linear_combination (2*U*V:ℤ)*hk
  have radial (z) (hz : z ∈ S.image scale) (w) (hw : w ∈ S.image scale)
      (zero : gaussianArea z w=0) : z=w ∨ z= -w := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    have cross : p.1*q.2=q.1*p.2 := by
      have mn : (U:ℤ)*V ≠ 0 := mul_ne_zero (by exact_mod_cast up.ne') (by exact_mod_cast vp.ne')
      have eq : (U:ℤ)*V*((p.1:ℤ)*q.2-(q.1:ℤ)*p.2)=0 := by
        dsimp [gaussianArea,scale] at zero
        linear_combination zero
      have eq0 := (mul_eq_zero.mp eq).resolve_left mn
      exact_mod_cast sub_eq_zero.mp eq0
    obtain ⟨hx,hy⟩ := primitive_positive_pair_rigid p.1 p.2 q.1 q.2 (bounds q hq).1
      (primitive p hp) (primitive q hq) cross
    exact Or.inl (congrArg scale (Prod.ext hx hy))
  have count := radial_modular_gaussian_count (S.image scale) (2*(U*V)^2) (m*U*V)
    (Nat.mul_pos (Nat.mul_pos mp up) vp) norm area radial
  rw [Finset.card_image_of_injective _ injective] at count
  have simplify : (16*(2*(U*V)^2)/(m*U*V)+4:ℚ) = 32*U*V/m+4 := by
    have un : (U:ℚ)≠0 := by exact_mod_cast up.ne'
    have vn : (V:ℚ)≠0 := by exact_mod_cast vp.ne'
    have mn : (m:ℚ)≠0 := by exact_mod_cast mp.ne'
    field_simp
    ring
  exact count.trans_eq (by push_cast; exact simplify)

/-- Integer form of the rectangle estimate, useful for weighted summation. -/
theorem primitive_congruence_box_count_mul (S : Finset (ℕ × ℕ)) (U V m : ℕ)
    (up : 0 < U) (vp : 0 < V) (mp : 0 < m) (a b : ℤ) (cop : IsCoprime b (m:ℤ))
    (primitive : ∀ p ∈ S, p.1.Coprime p.2)
    (bounds : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
    (congruence : ∀ p ∈ S, (m:ℤ) ∣ a*p.1-b*p.2) :
    S.card*m ≤ 32*U*V+4*m := by
  have h := primitive_congruence_box_count S U V m up vp mp a b cop primitive bounds congruence
  have mq : (0:ℚ) < m := by exact_mod_cast mp
  have divided : (S.card:ℚ) ≤ (32*U*V+4*m)/m := by
    calc
      _ ≤ _ := h
      _ = _ := by field_simp
  exact_mod_cast (le_div_iff₀ mq).mp divided

/-- A logarithmic number of rectangles covers the positive product region.
There is no unrestricted boundary term proportional to `P`. -/
theorem primitive_congruence_product_count (S : Finset (ℕ × ℕ)) (P m : ℕ) (mp : 0 < m)
    (a b : ℤ) (cop : IsCoprime b (m:ℤ))
    (primitive : ∀ p ∈ S, p.1.Coprime p.2)
    (positive : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2)
    (product : ∀ p ∈ S, p.1*p.2 ≤ P)
    (congruence : ∀ p ∈ S, (m:ℤ) ∣ a*p.1-b*p.2) :
    S.card*m ≤ (P.log2+1)*(64*P+4*m) := by
  classical
  let shell := fun p : ℕ × ℕ => p.1.log2
  let J := S.image shell
  have shells : J ⊆ Finset.range (P.log2+1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    have low : p.1 ≤ P := (Nat.le_mul_of_pos_right _ (positive p hp).2).trans (product p hp)
    have logs : p.1.log2 ≤ P.log2 := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.log_mono_right low
    exact Finset.mem_range.mpr (by dsimp [shell]; omega)
  have each (j : ℕ) : (S.filter (fun p => shell p=j)).card*m ≤ 64*P+4*m := by
    let T := S.filter (fun p => shell p=j)
    have bounds (p) (hp : p ∈ T) : 0 < p.1 ∧ p.1 ≤ 2^(j+1) ∧ 0 < p.2 ∧ p.2 ≤ P/2^j := by
      obtain ⟨hs,index⟩ := Finset.mem_filter.mp hp
      have pos := positive p hs
      have idx : p.1.log2=j := index
      refine ⟨pos.1,?_,pos.2,?_⟩
      · exact ((Nat.log2_lt pos.1.ne').mp (show p.1.log2<j+1 by omega)).le
      · have low : 2^j ≤ p.1 := by simpa only [idx] using Nat.log2_self_le pos.1.ne'
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr
        have h := Nat.mul_le_mul_right p.2 low
        nlinarith only [h,product p hs]
    change T.card*m ≤ 64*P+4*m
    by_cases ne : T.Nonempty
    · obtain ⟨p,hp⟩ := ne
      have vp : 0 < P/2^j := (bounds p hp).2.2.1.trans_le (bounds p hp).2.2.2
      have bnd := primitive_congruence_box_count_mul T (2^(j+1)) (P/2^j) m (by positivity) vp mp a b cop
        (fun p hp => primitive p (Finset.mem_filter.mp hp).1) bounds
        (fun p hp => congruence p (Finset.mem_filter.mp hp).1)
      have xy : 2^(j+1)*(P/2^j) ≤ 2*P := by
        have h := Nat.div_mul_le_self P (2^j)
        rw [pow_succ]
        nlinarith only [h]
      nlinarith only [bnd,xy]
    · simp only [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,zero_mul]
      exact Nat.zero_le _
  have cards := Finset.card_eq_sum_card_image shell S
  have jcard : J.card ≤ P.log2+1 := by simpa using Finset.card_le_card shells
  calc
    S.card*m = ∑ j∈J,(S.filter (fun p => shell p=j)).card*m := by rw [cards,Finset.sum_mul]
    _ ≤ ∑ _j∈J,(64*P+4*m) := Finset.sum_le_sum (fun j _ => each j)
    _ = J.card*(64*P+4*m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ jcard

end
end NoFourCircle.Arithmetic
