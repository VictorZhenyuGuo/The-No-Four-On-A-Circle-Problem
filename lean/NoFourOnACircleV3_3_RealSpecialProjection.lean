import NoFourOnACircleV3_2_RationalBandwidth
import NoFourOnACircleV3_3_RealIntervalDensity

/-! Real finite special-direction kernels and the manuscript projection bounds.
The functions below use the finite integer displacement sums directly. Neither
alpha nor beta is rounded, and the real bandwidth enters its literal floor. -/
namespace NoFourCircle.RealSpecialProjection
open CyclicProjection BandwidthImplementation
noncomputable section
set_option maxHeartbeats 1200000

/-- Real-valued one-displacement slice mass. -/
def single (N l : ℕ) (count : ℤ→ℕ) : ℝ :=
  ((N:ℝ)/(width l:ℝ))*(bandSum (fun z=>(count z:ℤ)) l:ℝ)

/-- Real-valued two-displacement convolution slice mass. -/
def pair (N l : ℕ) (count : ℤ→ℕ) : ℝ :=
  ((N:ℝ)/(width l:ℝ)^2)*(bandSum (fun x=>bandSum (fun y=>(count (x+y):ℤ)) l) l:ℝ)

def projected (N l : ℕ) (t : ℤ) (a b v : ℝ) : ℝ :=
  (a+b-a*b*v)*single N l (cyclicAt N t)+a*b*v*pair N l (cyclicAt N t)

/-- The literal n^{-2} off-diagonal projection of the real cyclic kernel. -/
def tau (n s : ℕ) (d : Bool) (H : ℝ) : ℝ :=
  ((spectrum n d).map (fun N=>single N ⌊(N:ℝ)/H⌋₊
    (cyclicDistinctAt N ((s:ℤ)-((n-N:ℕ):ℤ))))).sum/(n:ℝ)^2

/-- The combined kernel projection, retaining diagonal terms. -/
def U (n s : ℕ) (d : Bool) (a b H : ℝ) : ℝ :=
  ((spectrum n d).map (fun N=>projected N ⌊(N:ℝ)/H⌋₊
    ((s:ℤ)-((n-N:ℕ):ℤ)) a b ((N:ℝ)/(n:ℝ)))).sum/(n:ℝ)^2

def directionExcess (n : ℕ) (d : Bool) (a b H : ℝ) : ℝ :=
  ((List.range (2*n-1)).map (fun s=>max (U n s d a b H+2*(a*b*tau n s d H)-2) 0)).sum

def excess (n : ℕ) (a b H : ℝ) : ℝ :=
  (2*directionExcess n false a b H+2*directionExcess n true a b H)/(2*(n:ℝ))

private theorem single_cast (N l : ℕ) (count : ℤ→ℕ) :
    (singleMass N l count:ℝ)=single N l count := by
  simp [singleMass,single]

private theorem pair_cast (N l : ℕ) (count : ℤ→ℕ) :
    (pairMass N l count:ℝ)=pair N l count := by
  simp [pairMass,pair]

private theorem projected_cast (N l : ℕ) (t : ℤ) (a b v : ℚ) :
    (lineProjected N l t a b v:ℝ)=projected N l t a b v := by
  simp [lineProjected,projected,single_cast,pair_cast]

private theorem floor_cast (N : ℕ) (H : ℚ) :
    halfBand N H=⌊(N:ℝ)/(H:ℝ)⌋₊ := by
  unfold halfBand
  have cast : (((N:ℚ)/H:ℚ):ℝ)=(N:ℝ)/(H:ℝ) := by push_cast; rfl
  rw [←cast]
  change ((N:ℚ)/H).floor.toNat=(⌊(((N:ℚ)/H:ℚ):ℝ)⌋:ℤ).toNat
  rw [Rat.floor_cast]
  rfl

private theorem tau_cast (n s : ℕ) (d : Bool) (H : ℚ) :
    (CyclicProjection.tau n s d H:ℝ)=tau n s d H := by
  change ((((spectrum n d).map (fun N=>singleMass N (halfBand N H)
    (cyclicDistinctAt N ((s:ℤ)-((n-N:ℕ):ℤ))))).sum/(n:ℚ)^2:ℚ):ℝ)=_
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_list_sum,List.map_map]
  simp only [tau,Function.comp_def,single_cast,floor_cast]

private theorem U_cast (n s : ℕ) (d : Bool) (a b H : ℚ) :
    (CyclicProjection.U n s d a b H:ℝ)=U n s d a b H := by
  change ((((spectrum n d).map (fun N=>lineProjected N (halfBand N H)
    ((s:ℤ)-((n-N:ℕ):ℤ)) a b ((N:ℚ)/(n:ℚ)))).sum/(n:ℚ)^2:ℚ):ℝ)=_
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_list_sum,List.map_map]
  simp only [U,Function.comp_def,projected_cast,floor_cast,Rat.cast_div,Rat.cast_natCast]

private theorem direction_cast (n : ℕ) (d : Bool) (a b H : ℚ) :
    (CyclicProjection.normalizedDirection n d a b H:ℝ)=directionExcess n d a b H := by
  simp only [CyclicProjection.normalizedDirection,Rat.cast_list_sum,List.map_map,Function.comp_def,
    Rat.cast_max,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_zero,U_cast,tau_cast,directionExcess]

private theorem continuous_U (n s : ℕ) (d : Bool) (H : ℝ) :
    Continuous (fun x : ℝ×ℝ=>U n s d x.1 x.2 H) := by
  unfold U projected
  fun_prop

private theorem continuous_excess (n : ℕ) (H : ℝ) :
    Continuous (fun x : ℝ×ℝ=>excess n x.1 x.2 H) := by
  unfold excess directionExcess U projected
  fun_prop

/-- Uniform real alpha and beta, before changing the bandwidth representation. -/
theorem rational_bandwidth_projection {n : ℕ} (hn : 0<n) {H : ℚ} (hH : 2≤H)
    (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) :
    (∀s d,tau n s d H≤1+3*(H:ℝ)/n ∧ a*b*tau n s d H≤U n s d a b H) ∧
    excess n a b H≤43/(12*(H:ℝ))+28*(H:ℝ)/n := by
  have rat (a b : ℚ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) :=
    CyclicProjection.projection_lemma hn ha hb hH
  constructor
  · intro s d
    have t:=(Rat.cast_le (K:=ℝ)).mpr ((rat 0 0 (by norm_num) (by norm_num)).1 s d).1
    simp only [tau_cast,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] at t
    refine ⟨t,?_⟩
    have cont : Continuous (fun x : ℝ×ℝ=>x.1*x.2*tau n s d H-U n s d x.1 x.2 H) := by
      exact ((continuous_fst.mul continuous_snd).mul continuous_const).sub (continuous_U n s d H)
    have bound := RealIntervalDensity.rational_box_le
      (fun x : ℝ×ℝ=>x.1*x.2*tau n s d H-U n s d x.1 x.2 H) 0 cont
      (fun x y hx hy=>by
        have h:=(Rat.cast_le (K:=ℝ)).mpr ((rat x y hx hy).1 s d).2
        simp only [Rat.cast_mul,tau_cast,U_cast] at h
        exact sub_nonpos.mpr h) a b ha hb
    exact sub_nonpos.mp bound
  · apply RealIntervalDensity.rational_box_le (fun x : ℝ×ℝ=>excess n x.1 x.2 H)
      (43/(12*(H:ℝ))+28*(H:ℝ)/n) (continuous_excess n H) _ a b ha hb
    intro x y hx hy
    have h:=(Rat.cast_le (K:=ℝ)).mpr (rat x y hx hy).2
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,direction_cast,excess] using h

private theorem length_le {n N : ℕ} {d : Bool} (mem : N∈spectrum n d) : N≤n := by
  cases d <;> simp [CyclicProjection.spectrum,List.mem_range] at mem <;> omega

private theorem tau_same (n s : ℕ) (d : Bool) (q : ℚ) (H : ℝ)
    (bands : ∀N≤n,halfBand N q=⌊(N:ℝ)/H⌋₊) : tau n s d q=tau n s d H := by
  unfold tau
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro N mem
  rw [←floor_cast,bands N (length_le mem)]

private theorem U_same (n s : ℕ) (d : Bool) (q : ℚ) (H a b : ℝ)
    (bands : ∀N≤n,halfBand N q=⌊(N:ℝ)/H⌋₊) : U n s d a b q=U n s d a b H := by
  unfold U
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro N mem
  rw [←floor_cast,bands N (length_le mem)]

private theorem excess_same (n : ℕ) (q : ℚ) (H a b : ℝ)
    (bands : ∀N≤n,halfBand N q=⌊(N:ℝ)/H⌋₊) : excess n a b q=excess n a b H := by
  unfold excess directionExcess
  simp_rw [tau_same n _ _ q H bands,U_same n _ _ q H a b bands]

private theorem reciprocal_bound {n : ℕ} (hn : 0<n) {q : ℚ} (qp : 0<q)
    {H : ℝ} (hp : 0<H) (bands : halfBand n q=⌊(n:ℝ)/H⌋₊) :
    1/(q:ℝ)≤1/H+1/(n:ℝ) := by
  have np : (0:ℝ)<n:=by exact_mod_cast hn
  have qq : (0:ℝ)<q:=by exact_mod_cast qp
  have upper:=Nat.lt_floor_add_one ((n:ℝ)/(q:ℝ))
  rw [←floor_cast,bands] at upper
  have lower:=Nat.floor_le (show 0≤(n:ℝ)/H by positivity)
  have bound : (n:ℝ)/(q:ℝ)≤(n:ℝ)/H+1:=by linarith
  apply (mul_le_mul_iff_right₀ np).mp
  convert bound using 1 <;> field_simp

/-- Lemma special with arbitrary real alpha,beta and the literal real H.
The leading wrap coefficient remains exactly 43/12; floor realization only
increases the absolute O(H/n) constant from 28 to 32. -/
theorem projection_lemma_coarse {n : ℕ} (hn : 0<n) {a b H : ℝ}
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2<H) :
    (∀s d,tau n s d H≤1+3*H/n ∧ a*b*tau n s d H≤U n s d a b H) ∧
    excess n a b H≤43/(12*H)+32*H/n := by
  obtain ⟨q,qp,qH,_,bands⟩:=rational_bandwidth n (H:=H) (tol:=1) hH (by norm_num)
  have base:=rational_bandwidth_projection hn qp.le a b ha hb
  have nn : (0:ℝ)≤n:=Nat.cast_nonneg n
  have point := fun s d=>tau_same n s d q H bands
  have proj := fun s d=>U_same n s d q H a b bands
  refine ⟨?_,?_⟩
  · intro s d
    have z:=base.1 s d
    rw [point s d,proj s d] at z
    refine ⟨z.1.trans ?_,z.2⟩
    gcongr
  · rw [excess_same n q H a b bands] at base
    have reciprocal:=reciprocal_bound hn (lt_trans (by norm_num) qp) (lt_trans (by norm_num) hH) (bands n le_rfl)
    have first:=mul_le_mul_of_nonneg_left reciprocal (by norm_num : (0:ℝ)≤43/12)
    have second:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qH (by norm_num : (0:ℝ)≤28)) nn
    have last:=div_le_div_of_nonneg_right (show (43/12:ℝ)≤4*H by linarith) nn
    have cost : 43/(12*(q:ℝ))+28*(q:ℝ)/n≤43/(12*H)+32*H/n := by
      simp only [div_eq_mul_inv,mul_inv_rev] at first second last ⊢
      norm_num at first second last ⊢
      linarith only [first,second,last]
    exact base.2.trans cost

/-- The exact same explicit finite-size constants as the rational projection
lemma, for all real intensities and real bandwidths. -/
theorem projection_lemma {n : ℕ} (hn : 0<n) {a b H : ℝ}
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2<H) :
    (∀s d,tau n s d H≤1+3*H/n ∧ a*b*tau n s d H≤U n s d a b H) ∧
    excess n a b H≤43/(12*H)+28*H/n := by
  refine ⟨(projection_lemma_coarse hn ha hb hH).1,?_⟩
  apply le_of_forall_pos_le_add
  intro ε ep
  have hp : 0<H:=by linarith only [hH]
  obtain ⟨q,qp,qH,near,bands⟩:=rational_bandwidth n (H:=H) (tol:=ε*H/43) hH (by positivity)
  have qq : (2:ℝ)<q:=by exact_mod_cast qp
  have qpos : (0:ℝ)<q:=by linarith only [qq]
  have base:=(rational_bandwidth_projection hn qp.le a b ha hb).2
  rw [excess_same n q H a b bands] at base
  have close : 43*(H-(q:ℝ))≤ε*H:=by linarith only [near]
  have extra:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤12*(q:ℝ) by linarith only [qq])
    (show 0≤ε*H by positivity)
  have correction : 43/(12*(q:ℝ))≤43/(12*H)+ε := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<12*(q:ℝ)*H by positivity)).mp
    have left : (12*(q:ℝ)*H)*(43/(12*(q:ℝ)))=43*H:=by field_simp
    have right : (12*(q:ℝ)*H)*(43/(12*H)+ε)=43*(q:ℝ)+12*(q:ℝ)*ε*H:=by field_simp
    rw [left,right]
    nlinarith only [close,extra]
  have tail:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qH (by norm_num : (0:ℝ)≤28))
    (Nat.cast_nonneg n : (0:ℝ)≤n)
  linarith only [base,correction,tail]

end
end NoFourCircle.RealSpecialProjection
