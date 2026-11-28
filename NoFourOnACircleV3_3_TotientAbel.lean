import NoFourOnACircleV3_3_TotientQuantitativeBounds

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Finite Abel summation with a right-shifted endpoint; the empty interval
is included, so no asymptotic or convergence assumption enters this identity. -/
theorem abel_cube (B : ℕ→ℝ) (R j : ℕ) :
    (∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3)=
      B (R+j)/((R+j+1:ℕ):ℝ)^3-B R/((R+1:ℕ):ℝ)^3+
      ∑i∈range j,B (R+i+1)*(1/((R+i+1:ℕ):ℝ)^3-1/((R+i+2:ℕ):ℝ)^3) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [sum_range_succ] at *
    rw [ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc]
    ring

theorem inverse_square_interval {R : ℕ} (rp : 1≤R) (j : ℕ) :
    (∑i∈range j,1/((R+i+1:ℕ):ℝ)^2)≤1/(R:ℝ)-1/((R+j:ℕ):ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have step := reciprocal_square_step (n:=R+j) (by omega)
    simp only [Nat.cast_add,Nat.cast_one,add_assoc] at ih step ⊢
    linarith only [ih,step]

theorem cube_difference_bound (x : ℝ) (xp : 0<x) :
    0≤1/x^3-1/(x+1)^3 ∧ x^2*(1/x^3-1/(x+1)^3)≤3/x^2 := by
  have q : 0<x+1 := by positivity
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos xp 3)
      (pow_le_pow_left₀ xp.le (by linarith) 3))
  · have eq : x^2*(1/x^3-1/(x+1)^3)=(3*x^2+3*x+1)/(x*(x+1)^3) := by field_simp;ring
    rw [eq]
    apply (div_le_div_iff₀ (mul_pos xp (pow_pos q 3)) (pow_pos xp 2)).mpr
    nlinarith only [pow_nonneg xp.le 3,sq_nonneg x,xp]

theorem cubic_endpoint {δ x B : ℝ} (dp : 0≤δ) (xp : 0<x) (bound : |B|≤δ*x^2) :
    |B/(x+1)^3|≤δ/x := by
  have q : 0<x+1 := by positivity
  rw [abs_div,abs_of_pos (pow_pos q 3)]
  apply (div_le_div_of_nonneg_right bound (pow_pos q 3).le).trans
  have grow : x^3≤(x+1)^3 := pow_le_pow_left₀ xp.le (by linarith) 3
  apply (div_le_div_iff₀ (pow_pos q 3) xp).mpr
  have s := mul_le_mul_of_nonneg_left grow dp
  nlinarith only [s]

/-- A uniform relative square envelope gives a five-delta reciprocal tail
budget, with explicit endpoints and no use of an unproved summatory estimate. -/
theorem abel_cube_error (B : ℕ→ℝ) {R : ℕ} (rp : 1≤R) {δ : ℝ} (dp : 0≤δ)
    (bound : ∀h, R≤h→|B h|≤δ*(h:ℝ)^2) (j : ℕ) :
    |∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3|≤5*δ/(R:ℝ) := by
  have rpos : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have ep := cubic_endpoint dp rpos (bound R le_rfl)
  have npos : (0:ℝ)<(R+j:ℕ) := by exact_mod_cast (show 0<R+j by omega)
  have np := cubic_endpoint dp npos (bound (R+j) (by omega))
  have inv : 1/((R+j:ℕ):ℝ)≤1/(R:ℝ) := one_div_le_one_div_of_le rpos (by exact_mod_cast Nat.le_add_right R j)
  have np' : |B (R+j)/((R+j+1:ℕ):ℝ)^3|≤δ/(R:ℝ) := by
    have q := mul_le_mul_of_nonneg_left inv dp
    push_cast at np ⊢
    simp only [mul_one_div,Nat.cast_add] at q
    exact np.trans q
  have each i : |B (R+i+1)*(1/((R+i+1:ℕ):ℝ)^3-1/((R+i+2:ℕ):ℝ)^3)|≤
      3*δ/((R+i+1:ℕ):ℝ)^2 := by
    let h : ℕ:=R+i+1
    have hp : (0:ℝ)<h := by exact_mod_cast (show 0<h by dsimp [h];omega)
    have b := bound h (by dsimp [h];omega)
    have cb := cube_difference_bound (h:ℝ) hp
    have c := mul_le_mul_of_nonneg_right b cb.1
    have t := mul_le_mul_of_nonneg_left cb.2 dp
    rw [abs_mul]
    have eq : ((R+i+2:ℕ):ℝ)=(h:ℝ)+1 := by dsimp [h];push_cast;ring
    rw [eq]
    change |B h| * |1/(h:ℝ)^3-1/((h:ℝ)+1)^3|≤3*δ/(h:ℝ)^2
    rw [abs_of_nonneg cb.1]
    calc
      _≤δ*(h:ℝ)^2*(1/(h:ℝ)^3-1/((h:ℝ)+1)^3) := c
      _=δ*((h:ℝ)^2*(1/(h:ℝ)^3-1/((h:ℝ)+1)^3)) := by ring
      _≤δ*(3/(h:ℝ)^2) := t
      _=_ := by ring
  have sums := (Finset.abs_sum_le_sum_abs (s:=range j)
    (f:=fun i=>B (R+i+1)*(1/((R+i+1:ℕ):ℝ)^3-1/((R+i+2:ℕ):ℝ)^3))).trans
      (Finset.sum_le_sum (fun i _=>each i))
  have pay := mul_le_mul_of_nonneg_left (inverse_square_interval rp j) (show 0≤3*δ by positivity)
  have eq : (∑i∈range j,3*δ/((R+i+1:ℕ):ℝ)^2)=
      3*δ*(∑i∈range j,1/((R+i+1:ℕ):ℝ)^2) := by simp_rw [div_eq_mul_inv];rw [mul_sum];simp
  rw [eq] at sums
  have sump : |∑i∈range j,B (R+i+1)*(1/((R+i+1:ℕ):ℝ)^3-1/((R+i+2:ℕ):ℝ)^3)|≤3*δ/(R:ℝ) := by
    have nn : 0≤3*δ/((R+j:ℕ):ℝ) := by positivity
    simp only [div_eq_mul_inv] at sums pay nn ⊢
    nlinarith only [sums,pay,nn]
  rw [abel_cube]
  have tri := abs_add_le (B (R+j)/((R+j+1:ℕ):ℝ)^3-B R/((R+1:ℕ):ℝ)^3)
    (∑i∈range j,B (R+i+1)*(1/((R+i+1:ℕ):ℝ)^3-1/((R+i+2:ℕ):ℝ)^3))
  have edge := abs_sub (B (R+j)/((R+j+1:ℕ):ℝ)^3) (B R/((R+1:ℕ):ℝ)^3)
  push_cast at ep
  push_cast at edge tri np' sump ⊢
  simp only [div_eq_mul_inv] at tri edge ep np' sump ⊢
  linarith only [tri,edge,ep,np',sump]

end
end NoFourCircle.TotientQuantitative
