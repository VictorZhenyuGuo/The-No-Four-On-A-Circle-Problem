import NoFourOnACircleV3_3_HostThirdLineMean

/-! # Sharper ordinary densities for host reference capacities -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SecondGraph HostKernel
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem ordinary_height (d : Direction) {r : ℕ} (mem : d∈inventory r) (sp : special d=false) : 2≤height d := by
  have fw := (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.1
  have nz : 0<height d := by
    by_contra! bad
    have x : d.1=0 := Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    have y : d.2=0 := Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    simp [forward,x,y] at fw
  have one : height d≠1 := of_decide_eq_false sp
  omega

theorem ordinary_norm_five (d : Direction) {r : ℕ} (mem : d∈inventory r) (sp : special d=false) :
    5≤ReflectionCount.norm (point d) := by
  have prim := (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2
  have ht := ordinary_height d mem sp
  have xp : 0<d.1.natAbs := by
    by_contra! zero
    have x0 : d.1=0 := Int.natAbs_eq_zero.mp (by omega)
    simp only [x0,Int.gcd_zero_left] at prim
    have h : height d=1 := by simp [height,x0,prim]
    omega
  have yp : 0<d.2.natAbs := by
    by_contra! zero
    have y0 : d.2=0 := Int.natAbs_eq_zero.mp (by omega)
    simp only [y0,Int.gcd_zero_right] at prim
    have h : height d=1 := by simp [height,y0,prim]
    omega
  change 5≤d.1.natAbs^2+d.2.natAbs^2
  change 2≤max d.1.natAbs d.2.natAbs at ht
  rcases le_total d.1.natAbs d.2.natAbs with h | h
  · rw [max_eq_right h] at ht
    nlinarith only [xp,ht]
  · rw [max_eq_left h] at ht
    nlinarith only [yp,ht]

def ordinaryPairCap (D : Data) (d : Direction) : ℚ := 2/(ReflectionCount.norm (point d):ℚ)+1/D.n

theorem ordinary_pair_cap (D : Data) (np : 0<D.n) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (sp : special (direction (R D.n) i)=false) :
    D.model.pairDensity (commonAxis i s)≤ordinaryPairCap D (direction (R D.n) i) := by
  let d := direction (R D.n) i
  let k := ReflectionCount.norm (point d)
  have member : d∈inventory (R D.n) := List.get_mem ..
  have prim := (Finset.mem_filter.mp (Finset.mem_toList.mp member)).2.2
  have kp : (0:ℚ)<k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<5) (ordinary_norm_five d member sp))
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have c := ReflectionCount.ordinary_pairs D.n (point d) s prim
  have div := Nat.div_mul_le_self (2*(D.n-1)) k
  have mass : (AxisAssignments.pairs D.n (point d) s).length*k≤D.n*(2*D.n+k) := by
    have mult := Nat.mul_le_mul_right k c
    nlinarith only [mult,div,Nat.sub_le D.n 1]
  have realMass : ((AxisAssignments.pairs D.n (point d) s).length:ℚ)*k≤(D.n:ℚ)*(2*D.n+k) := by exact_mod_cast mass
  apply (pair_density_bound D i s).trans
  change _≤2/(k:ℚ)+1/D.n
  apply (div_le_iff₀ (sq_pos_of_pos nr)).mpr
  apply (le_of_mul_le_mul_right ?_ kp)
  have eq : (2/(k:ℚ)+1/D.n)*(D.n:ℚ)^2*k=(D.n:ℚ)*(2*D.n+k) := by field_simp
  rw [eq]
  exact realMass

theorem ordinary_pair_cap_half (D : Data) (nlarge : 10≤D.n) (d : Direction)
    (mem : d∈inventory (R D.n)) (sp : special d=false) : ordinaryPairCap D d≤1/2 := by
  have kr : (5:ℚ)≤ReflectionCount.norm (point d) := by exact_mod_cast ordinary_norm_five d mem sp
  have nr : (10:ℚ)≤D.n := by exact_mod_cast nlarge
  have first := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2) (by norm_num : (0:ℚ)<5) kr
  have second := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)<10) nr
  dsimp only [ordinaryPairCap]
  linarith only [first,second]

theorem ordinary_density_sharp (D : Data) (np : 0<D.n) (d p : Site)
    (hp : p∈D.sites) (mem : d∈inventory (R D.n)) (sp : special d=false) :
    ordinaryDensity D.model d p≤ordinaryPairCap D d/(height d:ℚ) := by
  let L := prunedHostLine D d p
  let v := fun u=>D.model.pairDensity (ProbeGraph.axisOf p u)
  let Q := ordinaryPairCap D d
  have hp' : (0:ℚ)<height d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (ordinary_height d mem sp))
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have qn : 0≤Q := by dsimp only [Q,ordinaryPairCap];positivity
  have one (u) (hu : u∈L) : v u≤Q := by
    obtain ⟨inside,ne⟩ := List.mem_filter.mp hu
    obtain ⟨hu,along⟩ := List.mem_filter.mp inside
    obtain ⟨i,s,rfl,eq⟩ := ThirdLayer.SquareReference.axis_along d p u mem
      (site_grid D hp) (site_grid D hu) (of_decide_eq_true ne).symm along
    change D.model.pairDensity (ProbeGraph.axisOf p u)≤_
    rw [eq]
    exact ordinary_pair_cap D np i s sp
  have sum : FractionalClipping.total L v≤(L.length:ℚ)*Q := by
    change (L.map v).sum≤_
    exact (List.sum_le_sum (fun u hu=>one u hu)).trans_eq (by simp)
  have geo : (L.length:ℚ)*(height d:ℚ)≤D.n := by
    exact_mod_cast pruned_host_length D d p hp (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2
  change FractionalClipping.total L v/(D.n:ℚ)≤Q/(height d:ℚ)
  apply (div_le_div_iff₀ nr hp').mpr
  have a := mul_le_mul_of_nonneg_right sum hp'.le
  have b := mul_le_mul_of_nonneg_right geo qn
  nlinarith only [a,b]

theorem ordinary_density_quarter (D : Data) (nlarge : 10≤D.n) (d p : Site)
    (hp : p∈D.sites) (mem : d∈inventory (R D.n)) (sp : special d=false) :
    ordinaryDensity D.model d p≤1/4 := by
  have ht : (2:ℚ)≤height d := by exact_mod_cast ordinary_height d mem sp
  have hh : (0:ℚ)<height d := by linarith
  have raw := ordinary_density_sharp D (by omega) d p hp mem sp
  have cap := ordinary_pair_cap_half D nlarge d mem sp
  exact raw.trans ((div_le_div_of_nonneg_right cap hh.le).trans
    ((div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1/2) (by norm_num : (0:ℚ)<2) ht).trans_eq (by norm_num)))

end
end NoFourCircle.HostThird
