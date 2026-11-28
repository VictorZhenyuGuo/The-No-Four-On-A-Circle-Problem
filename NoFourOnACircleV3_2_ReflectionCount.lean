import NoFourOnACircleV3_2_FirstMatching
import Mathlib.RingTheory.Coprime.Basic

/-! # Integral roots of a bisector in the square -/
namespace NoFourCircle.ReflectionCount
open RootTestGeometry AxisAssignments FirstLineGraph
noncomputable section

def norm (d : GridPoint) : ℕ := d.x.natAbs^2+d.y.natAbs^2
theorem cast_norm (d : GridPoint) : (norm d:ℤ)=d.x^2+d.y^2 := by
  simp [norm,sq_abs]

theorem pair_mem {n d c} {a : RootPair} (h : a∈pairs n d c) :
    a.1∈squarePoints n ∧ a.2∈squarePoints n ∧ a.2≠a.1 ∧ Reflected d c a.2 a.1 := by
  obtain ⟨p,hp,hh⟩:=List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hh
  exact ⟨hp,(List.mem_filter.mp hu).1,of_decide_eq_true (List.mem_filter.mp hu).2⟩

theorem nodup (n d c) : (pairs n d c).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _
    apply List.pairwise_map.mpr
    exact ((gridRows_nodup n 0 n).sublist List.filter_sublist).imp (fun i eqn=>i (Prod.mk.inj eqn).2)
  · apply (gridRows_nodup n 0 n).imp
    intro a b ne p hp q hq eqn
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hq
    exact ne (Prod.mk.inj eqn).1

private theorem swap {d c u p} (h : Reflected d c u p) : Reflected d c p u := by
  obtain ⟨l,b⟩:=h
  exact ⟨by unfold parallel at *;linarith,by linarith⟩

private theorem rat_line {d c u p} (prim : Int.gcd d.x d.y=1) (h : Reflected d c u p) :
    (norm d:ℤ) ∣ c-2*(d.x*p.x+d.y*p.y) := by
  obtain ⟨s,t,bez⟩:=LightTrapezoid.coprime_bezout prim
  obtain ⟨line,eqn⟩:=h
  let x:=u.x-p.x
  let y:=u.y-p.y
  have det : d.x*y=d.y*x := by dsimp [x,y];unfold parallel at line;linarith
  have hx : x=d.x*(s*x+t*y) := by linear_combination -x*bez-t*det
  have hy : y=d.y*(s*x+t*y) := by linear_combination -y*bez+s*det
  refine ⟨s*x+t*y,?_⟩
  rw [cast_norm]
  change u.x-p.x=_ at hx
  change u.y-p.y=_ at hy
  linear_combination -eqn+d.x*hx+d.y*hy

/-- In each horizontal row the doubled abscissae of integral roots are
congruent modulo the full squared Euclidean length of the primitive normal. -/
theorem row_divides {d c u v p q} (prim : Int.gcd d.x d.y=1)
    (P : Reflected d c u p) (Q : Reflected d c v q) (row : p.y=q.y) :
    (norm d:ℤ)∣2*q.x-2*p.x := by
  obtain ⟨s,t,bez⟩:=LightTrapezoid.coprime_bezout prim
  have co : IsCoprime d.y d.x := ⟨t,s,by linarith only [bez]⟩
  have sq : IsCoprime (d.y*d.y+d.x*d.x) d.x := (co.mul_left co).add_mul_left_left d.x
  have cn : IsCoprime (norm d:ℤ) d.x := by rw [cast_norm];convert sq using 1; ring
  apply cn.dvd_of_dvd_mul_left
  have z := dvd_sub (rat_line prim P) (rat_line prim Q)
  rwa [show (c-2*(d.x*p.x+d.y*p.y))-(c-2*(d.x*q.x+d.y*q.y))=d.x*(2*q.x-2*p.x) by rw [row];ring] at z

private theorem same_bin {x y m : ℕ} (e : x/m=y/m) (d : (m:ℤ)∣(y:ℤ)-(x:ℤ)) : x=y := by
  have h : (x:ℤ)%(m:ℤ)=(y:ℤ)%(m:ℤ) := Int.modEq_iff_dvd.mpr d
  rw [←Int.natCast_emod,←Int.natCast_emod] at h
  have r:=Int.ofNat_inj.mp h
  have z:=Nat.mod_add_div x m
  rw [e,r,Nat.mod_add_div] at z
  exact z.symm

theorem ordinary_pairs (n : ℕ) (d : GridPoint) (c : ℤ) (prim : Int.gcd d.x d.y=1) :
    (pairs n d c).length≤n*((2*(n-1))/norm d+1) := by
  let L:=(pairs n d c).toFinset
  let enc:=fun a : RootPair=>(a.1.y.toNat,(2*a.1.x.toNat)/norm d)
  have nz : d.x≠0 ∨ d.y≠0 := by by_contra! h;simp [h.1,h.2] at prim
  have rect {p : GridPoint} (hp : p∈squarePoints n) := (mem_rectanglePoints_iff.mp hp)
  have inj : Set.InjOn enc (L:Set RootPair) := by
    intro a ha b hb eqn
    obtain ⟨ab,_,_,ar⟩:=pair_mem (List.mem_toFinset.mp ha)
    obtain ⟨bb,_,_,br⟩:=pair_mem (List.mem_toFinset.mp hb)
    obtain ⟨a0,_,ay,_⟩:=rect ab
    obtain ⟨b0,_,by0,_⟩:=rect bb
    have ey:=congrArg Prod.fst eqn
    change a.1.y.toNat=b.1.y.toNat at ey
    have row : a.1.y=b.1.y := by omega
    have divs:=row_divides prim ar br row
    have step : (norm d:ℤ)∣((2*b.1.x.toNat:ℕ):ℤ)-((2*a.1.x.toNat:ℕ):ℤ) := by
      simpa [Int.toNat_of_nonneg a0,Int.toNat_of_nonneg b0] using divs
    have bin:=same_bin (congrArg Prod.snd eqn) step
    have equal : a.1=b.1 := by
      have xeq : a.1.x=b.1.x := by omega
      exact (show ∀ p q : GridPoint,p.x=q.x → p.y=q.y → p=q by rintro ⟨x,y⟩ ⟨z,w⟩ rfl rfl;rfl) _ _ xeq row
    exact Prod.ext equal (reflection_unique nz (equal ▸ swap ar) (swap br))
  have map : Set.MapsTo enc (L:Set RootPair) (↑(Finset.range n ×ˢ Finset.range ((2*(n-1))/norm d+1))) := by
    intro a ha
    have h:=(rect (pair_mem (List.mem_toFinset.mp ha)).1)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp [enc];omega),Finset.mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  simpa only [L,List.toFinset_card_of_nodup (nodup n d c),Finset.card_product,Finset.card_range] using
    (Finset.card_le_card_of_injOn enc map inj)

theorem board_cap (n : ℕ) (d : GridPoint) (c : ℤ) (nz : d.x≠0 ∨ d.y≠0) :
    (pairs n d c).length≤n*n := by
  let P:=(pairs n d c).toFinset
  have bound:=Finset.card_le_card_of_injOn (s:=P) (t:=(squarePoints n).toFinset) Prod.fst
    (fun p hp=>List.mem_toFinset.mpr (pair_mem (List.mem_toFinset.mp hp)).1)
    (by
      intro a ha b hb h
      have ap:=swap (pair_mem (List.mem_toFinset.mp ha)).2.2.2
      have bp:=swap (pair_mem (List.mem_toFinset.mp hb)).2.2.2
      exact Prod.ext h (reflection_unique nz (h ▸ ap) bp))
  simpa only [P,List.toFinset_card_of_nodup (nodup n d c),squarePoints,rectanglePoints,
    List.toFinset_card_of_nodup (gridRows_nodup n 0 n),length_gridRowsFrom] using bound

/-- The deterministic normalized leading load in the ordinary-axis clipping
test is bounded by its advertised type factor on the actual root list. -/
theorem ordinary_capacity {n : ℕ} (d : GridPoint) (c : ℤ) (prim : Int.gcd d.x d.y=1)
    (size : (height (d.x,d.y))^2≤n) :
    ((pairs n d c).length:ℚ) ≤ min 1 (8/(height (d.x,d.y):ℚ)^2) * (n:ℚ)^2 := by
  let h:=height (d.x,d.y)
  have nz : d.x≠0 ∨ d.y≠0 := by by_contra! z;simp [z.1,z.2] at prim
  have hp : 0<h := by
    by_contra! no
    have xx : d.x.natAbs=0 := by dsimp [h,height] at no;omega
    have yy : d.y.natAbs=0 := by dsimp [h,height] at no;omega
    exact nz.elim (fun ne=>ne (Int.natAbs_eq_zero.mp xx)) (fun ne=>ne (Int.natAbs_eq_zero.mp yy))
  have nc : h^2≤norm d := by
    unfold norm; dsimp [h,height]
    rcases le_total d.x.natAbs d.y.natAbs with a|b
    · rw [max_eq_right a];omega
    · rw [max_eq_left b];omega
  have ratio : (2*(n-1)/norm d)*h^2≤2*n :=
    ((Nat.mul_le_mul_left _ nc).trans (Nat.div_mul_le_self ..)).trans (by omega)
  have ord := ordinary_pairs n d c prim
  have mass : (pairs n d c).length*h^2≤3*(n*n) := by
    calc _ ≤ (n*((2*(n-1))/norm d+1))*h^2 := Nat.mul_le_mul_right _ ord
         _ = n*((2*(n-1)/norm d)*h^2+h^2) := by ring
         _ ≤ n*(2*n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add ratio size)
         _ = _ := by ring
  have hh : (0:ℚ)<(h:ℚ)^2 := pow_pos (by exact_mod_cast hp) _
  rw [min_mul_of_nonneg _ _ (sq_nonneg _),one_mul]
  apply le_min
  · exact_mod_cast (by simpa [pow_two] using board_cap n d c nz : (pairs n d c).length≤n^2)
  · change _≤8/(h:ℚ)^2*(n:ℚ)^2
    rw [div_mul_eq_mul_div,(le_div_iff₀ hh)]
    have realMass : ((pairs n d c).length:ℚ)*(h:ℚ)^2≤3*((n:ℚ)*n) := by exact_mod_cast mass
    nlinarith only [realMass,sq_nonneg (n:ℚ)]

end
end NoFourCircle.ReflectionCount
