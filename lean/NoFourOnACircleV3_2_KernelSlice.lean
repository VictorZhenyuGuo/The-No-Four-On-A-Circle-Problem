import NoFourOnACircleV3_2_Pattern
namespace NoFourCircle.SpecialKernelSlice
open CyclicProjection
open scoped BigOperators

def slab (N : ℕ) (H : ℚ) (s : ℤ) (i : ℕ) :=
  if 0≤s-(i:ℤ) ∧ s-(i:ℤ)<(N:ℤ) then Kline N (halfBand N H) ((i:ℤ)-(s-(i:ℤ))) else 0

theorem slab_nonneg {N : ℕ} {H : ℚ} (s : ℤ) (hN : 0<N) (hp : 2<H)
    {i : ℕ} (hi : i<N) : 0≤slab N H s i := by
  unfold slab
  split
  · next a =>
      let j := (s-(i:ℤ)).toNat
      have hj : j<N := by dsimp [j];omega
      have r := (kernel_range (H:=H) hN hp hi hj).1
      simpa only [j,Int.toNat_of_nonneg a.1] using r
  · exact le_rfl

/-- Exact literal cyclic sum over i+j=s, with the endpoints restricted
to the line segment. Keeping a possible fixed point gives an upper bound
for the actual bisector sum. -/
theorem literal_slice {N : ℕ} {H : ℚ} (hN : 0<N) (hp : 2<H) (s : ℤ) :
    ∑i∈Finset.range N,slab N H s i≤(N:ℚ)+H := by
  let l:=halfBand N H
  let num:=fun (i:ℕ)=>if 0≤s-(i:ℤ) ∧ s-(i:ℤ)<(N:ℤ) then atomNumerator N l ((i:ℤ)-(s-(i:ℤ))) else 0
  have hl := halfBand_separated N hN H hp
  have f:=atom_fiber (l:=l) hN (by dsimp [l];omega) s false
  change (List.map (fun i : ℕ=>if (0≤s-(i:ℤ) ∧ s-(i:ℤ)<(N:ℤ) ∧ (false=false ∨ (i:ℤ)≠s-(i:ℤ))) then atomNumerator N l ((i:ℤ)-(s-(i:ℤ))) else 0) (List.range N)).sum=_ at f
  simp only [true_or,and_true,Bool.false_eq_true,if_false] at f
  have suma : ∑i∈Finset.range N,num i=bandSum (fun x=>(cyclicAt N s x:ℤ)) l := by
    simpa only [num,List.sum_toFinset _ List.nodup_range,List.toFinset_range] using f
  have valid (i : ℕ) : slab N H s i=((N:ℚ)/width l)*(num i:ℚ) := by
    dsimp [slab,num,l,Kline]
    split <;> simp
  simp_rw [valid]
  rw [←Finset.mul_sum,←Int.cast_sum,suma]
  exact normalized_cyclic N l s H (halfBand_spec N H hp.le).2.2

end NoFourCircle.SpecialKernelSlice
