import NoFourOnACircleV3_2_SquareProjection

/-! # The literal restricted convolution on the ranks of a special line -/
namespace NoFourCircle.SpecialProjection
open CyclicProjection SpecialKernelSlice
open scoped BigOperators
noncomputable section

def J (N l : ℕ) (i j : ℤ) : ℚ :=
  (∑v∈Finset.range N,Kline N l (i-v)*Kline N l (v-j))/(N:ℚ)

def slice (N : ℕ) (t : ℤ) (drop : Bool) (f : ℤ→ℤ→ℚ) :=
  ∑i∈Finset.range N, if 0≤t-(i:ℤ) ∧ t-(i:ℤ)<N ∧ (drop=false ∨ (i:ℤ)≠t-i) then f i (t-i) else 0

private theorem periodic (N l : ℕ) {x y : ℤ} (eq : (N:ℤ)∣x-y) : atomNumerator N l x=atomNumerator N l y := by
  apply band_congr; intro z _ _
  unfold residueIndicator
  simp only [Int.dvd_iff_dvd_of_dvd_sub (show (N:ℤ)∣(x-z)-(y-z) by simpa only [sub_sub_sub_cancel_right] using eq)]

private theorem shift (N l : ℕ) (hp : 0<N) (i j : ℤ) :
    ∑v∈Finset.range N,atomNumerator N l (i-v)*atomNumerator N l (v-j)=
      ∑u∈Finset.range N,atomNumerator N l u*atomNumerator N l ((i-j)-u) := by
  let f (v : ℕ) := ((i-v)%(N:ℤ)).toNat
  have red v : (f v:ℤ)=(i-v)%(N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small v : f v ∈ Finset.range N := by have a:=Int.emod_lt_of_pos (i-v) (by omega : (0:ℤ)<N);have :=red v; exact Finset.mem_range.mpr (by omega)
  have dvd v : (N:ℤ)∣(i-v)-(f v:ℤ) := by rw [red];have h : (N:ℤ)∣((i-v)%(N:ℤ))-(i-v) := Int.dvd_sub_self_of_emod_eq rfl;simpa only [neg_sub] using Int.dvd_neg.mpr h
  have inv v (hv : v∈Finset.range N) : f (f v)=v := by
    have h:=Int.dvd_sub (dvd (f v)) (dvd v)
    have b:(N:ℤ)∣(v:ℤ)-(f (f v):ℤ):=by convert h using 1;ring
    have a:=Finset.mem_range.mp (small (f v));have c:=Finset.mem_range.mp hv
    have e:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs b (by omega);omega
  apply Finset.sum_bij' (fun v _=>f v) (fun v _=>f v) (fun v _=>small v) (fun v _=>small v) inv inv
  intro v _
  rw [periodic N l (dvd v),periodic N l (x:=(v:ℤ)-j) (y:=(i-j)-(f v:ℤ)) (by convert Int.dvd_neg.mpr (dvd v) using 1;ring)]

theorem convolution (N l : ℕ) (hp : 0<N) (i j : ℤ) : J N l i j = ((N:ℚ)/(width l)^2)*
    (∑u∈Finset.range N,atomNumerator N l u*atomNumerator N l ((i-j)-u):ℤ) := by
  have nz : (N:ℚ)≠0 := by exact_mod_cast hp.ne'
  have w : width l≠0 := by unfold width;positivity
  unfold J Kline
  simp_rw [show ∀v:ℕ, ((N:ℚ)/width l*(atomNumerator N l (i-v):ℚ))*((N:ℚ)/width l*(atomNumerator N l ((v:ℤ)-j):ℚ))=
      ((N:ℚ)/width l)^2*((atomNumerator N l (i-v)*atomNumerator N l ((v:ℤ)-j):ℤ):ℚ) from by intro v;push_cast;ring]
  rw [←Finset.mul_sum,←Int.cast_sum,shift N l hp];field_simp

private theorem range_eq {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ→A) : ∑i∈Finset.range n,f i=((List.range n).map f).sum := by
  simpa only [List.toFinset_range] using List.sum_toFinset f (List.nodup_range (n:=n))

private theorem scaled (N : ℕ) (C : ℕ→Prop) [DecidablePred C] (x : ℚ) (f : ℕ→ℤ) :
    (∑i∈Finset.range N, if C i then x*(f i:ℚ) else 0)=x*((((List.range N).map (fun i=>if C i then f i else 0)).sum:ℤ):ℚ) := by
  rw [←range_eq,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;by_cases hi:C i <;> simp [hi]

theorem literal_K {N : ℕ} {H : ℚ} (hp : 0<N) (hh : 2<H) (t : ℤ) (drop : Bool) :
    slice N t drop (fun i j=>Kline N (halfBand N H) (i-j))=
    singleMass N (halfBand N H) (if drop then cyclicDistinctAt N t else cyclicAt N t) := by
  let l:=halfBand N H
  have sep:=halfBand_separated N hp H hh
  have a:=atom_fiber (l:=l) hp (by dsimp [l];omega) t drop
  change ((List.range N).map (fun i : ℕ=>if 0≤t-i ∧ t-i<(N:ℤ) ∧ (drop=false ∨ (i:ℤ)≠t-i) then atomNumerator N l ((i:ℤ)-(t-i)) else 0)).sum = _ at a
  unfold slice singleMass Kline
  change (∑i∈Finset.range N,if 0≤t-i ∧ t-i<(N:ℤ) ∧ (drop=false ∨ (i:ℤ)≠t-i) then (N:ℚ)/width l*(atomNumerator N l ((i:ℤ)-(t-i)):ℚ) else 0)=_
  rw [scaled,a];cases drop <;> rfl

theorem literal_J {N : ℕ} {H : ℚ} (hp : 0<N) (hh : 2<H) (t : ℤ) :
    slice N t false (J N (halfBand N H))=pairMass N (halfBand N H) (cyclicAt N t) := by
  let l:=halfBand N H
  have a:=convolution_fiber (l:=l) hp (halfBand_separated N hp H hh) t false
  change ((List.range N).map (fun i : ℕ=>if 0≤t-i ∧ t-i<(N:ℤ) ∧ (false=false ∨ (i:ℤ)≠t-i) then ((List.range N).map (fun v:ℕ=>atomNumerator N l v*atomNumerator N l (((i:ℤ)-(t-i))-v))).sum else 0)).sum = _ at a
  let C (i:ℕ):=0≤t-i ∧ t-i<(N:ℤ)
  let f (i:ℕ):=((List.range N).map (fun v:ℕ=>atomNumerator N l v*atomNumerator N l (((i:ℤ)-(t-i))-v))).sum
  unfold slice pairMass
  simp_rw [convolution N _ hp,range_eq (A:=ℤ)]
  simp only [Bool.false_eq_true,eq_self,true_or,and_true,if_false] at a ⊢
  change (∑i∈Finset.range N,if C i then (N:ℚ)/(width l)^2*(f i:ℚ) else 0)=_
  rw [scaled];dsimp only [C,f];rw [a]

end
end NoFourCircle.SpecialProjection
