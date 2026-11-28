import NoFourOnACircleV3_2_LineGraph
import Mathlib.Data.Int.ModEq
namespace NoFourCircle.FirstLineGraph
noncomputable section

abbrev height (d : ℤ×ℤ) := max d.1.natAbs d.2.natAbs
private def coord {n : ℕ} (axis : Bool) (p : Site n) : Fin n :=
  if axis then (finProdFinEquiv.symm p : Fin n × Fin n).1 else (finProdFinEquiv.symm p : Fin n × Fin n).2

private theorem same_block {x y h : ℕ} (q : x/h=y/h) (res : (h:ℤ) ∣ (y:ℤ)-(x:ℤ)) : x=y := by
  have md : (x:ℤ) % (h:ℤ)=(y:ℤ) % (h:ℤ) := Int.modEq_iff_dvd.mpr res
  rw [←Int.natCast_emod,←Int.natCast_emod] at md
  have r : x%h=y%h := Int.ofNat_inj.mp md
  have ax:= Nat.mod_add_div x h
  rw [r,q,Nat.mod_add_div] at ax
  exact ax.symm

private theorem fiber_step {n : ℕ} (d : ℤ×ℤ) (prim : Int.gcd d.1 d.2=1) (p q : Site n)
    (h : intercept d p=intercept d q) :
    ∃ t : ℤ, (coordinates q).1-(coordinates p).1=d.1*t ∧
      (coordinates q).2-(coordinates p).2=d.2*t := by
  obtain ⟨u,v,bez⟩ := LightTrapezoid.coprime_bezout prim
  let x := (coordinates q).1-(coordinates p).1
  let y := (coordinates q).2-(coordinates p).2
  have det : d.1*y=d.2*x := by dsimp [x,y]; unfold intercept at h; linarith
  refine ⟨u*x+v*y,?_,?_⟩
  · change x=d.1*(u*x+v*y)
    linear_combination -x*bez-v*det
  · change y=d.2*(u*x+v*y)
    linear_combination -y*bez+u*det

/-- Works also when the line has a single site, and includes the
endpoints of the square. -/
theorem fiber_card {n : ℕ} (d : ℤ×ℤ) (prim : Int.gcd d.1 d.2=1) (p : Site n) :
    (fiber d p).card≤ (n-1)/height d+1 := by
  let h := height d
  let ax := decide (d.2.natAbs≤d.1.natAbs)
  let m := fun q : Site n=>(coord ax q).val
  let step := if ax then d.1 else d.2
  have ab : step.natAbs=h := by
    by_cases he : d.2.natAbs≤d.1.natAbs
    · have a : (if ax then d.1 else d.2) = d.1 := by simp [ax,he]
      change (if ax then d.1 else d.2).natAbs=_
      rw [a]; exact (max_eq_left he).symm
    · have a : (if ax then d.1 else d.2) = d.2 := by simp [ax,he]
      change (if ax then d.1 else d.2).natAbs=_
      rw [a]; exact (max_eq_right (by omega)).symm
  have nonzero : step≠0 := by
    intro z
    rw [z] at ab
    have n1 : d.1=0 := Int.natAbs_eq_zero.mp (by dsimp [h,height] at ab; omega)
    have n2 : d.2=0 := Int.natAbs_eq_zero.mp (by dsimp [h,height] at ab; omega)
    simp [n1,n2] at prim
  have enc : (fiber d p).card≤ (Finset.range ((n-1)/h+1)).card := by
    apply Finset.card_le_card_of_injOn (fun q=>m q/h)
    · intro q _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show m q≤n-1 by have := (coord ax q).isLt; dsimp [m]; omega)))
    · intro x hx y hy eq
      have val {a : Site n} (ha : a∈fiber d p) : intercept d a=intercept d p := (Finset.mem_filter.mp ha).2
      have line := (val hx).trans (val hy).symm
      obtain ⟨t,hx',hy'⟩ := fiber_step d prim x y line
      have ident : (m y:ℤ)-(m x:ℤ)=step*t := by
        cases b : ax <;> simp only [m,coord,step,b,Bool.false_eq_true,if_false,if_true]
        · exact hy'
        · exact hx'
      have dvd : (h:ℤ) ∣ (m y:ℤ)-(m x:ℤ) := by
        rw [←ab,Int.natAbs_dvd]
        exact ⟨_,ident⟩
      have equal := same_block eq dvd
      have zero : step*t=0 := by rw [←ident,equal]; ring
      have tz := (mul_eq_zero.mp zero).resolve_left nonzero
      rw [tz,mul_zero] at hx' hy'
      exact coordinates_injective n (Prod.ext (sub_eq_zero.mp hx').symm (sub_eq_zero.mp hy').symm)
  simpa [h] using enc

/-- The line degree parameter of Sections 2 and 3, for the actual graph
rather than a bound on a formal shell. -/
theorem grid_degree_cap {m n : ℕ} (dir : Fin m→ℤ×ℤ) (prim : ∀i,Int.gcd (dir i).1 (dir i).2=1)
    (height_range : ∀i,1≤height (dir i) ∧ height (dir i)≤n)
    (v : Fin (m*(n*n))) :
    let G := graph (fun d (p : Site n)=>lineLabel (dir d) p)
    (G.degree v : ℝ) ≤ min 1 (4/(height (dir (G.vertexType v)):ℝ))*(n:ℝ) := by
  dsimp only
  obtain ⟨⟨d,c⟩,rfl⟩ := finProdFinEquiv.surjective v
  let key := fun i (q : Site n)=>lineLabel (dir i) q
  change ((graph key).degree (vertex d c) : ℝ)≤_
  rw [degree_eq]
  change _ ≤ min 1 (4/(height (dir ((finProdFinEquiv.symm (finProdFinEquiv (d,c))).1)):ℝ))*(n:ℝ)
  rw [Equiv.symm_apply_apply]
  let H := height (dir d)
  let A := Finset.univ.filter (fun q=>key d q=c)
  change (A.card:ℝ)≤min 1 (4/(H:ℝ))*n
  have lo := (height_range d).1
  have hi := (height_range d).2
  by_cases ne : A.Nonempty
  · obtain ⟨p,hp⟩ := ne
    have subset : A⊆fiber (dir d) p := by
      intro q hq
      have eq : lineLabel (dir d) q=lineLabel (dir d) p := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hp).2.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(label_eq ..).mp eq⟩
    have h := (Finset.card_le_card subset).trans (fiber_card (dir d) (prim d) p)
    change A.card≤(n-1)/H+1 at h
    have pos : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
    have nh : (H:ℝ)≤n := by exact_mod_cast hi
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n),one_mul]
    apply le_min
    · exact_mod_cast (show A.card≤n by have := Nat.div_le_self (n-1) H; omega)
    · have pbound := Nat.div_mul_le_self (n-1) H
      have main : A.card*H≤4*n := by
        have z:=Nat.mul_le_mul_right H h
        rw [Nat.add_mul,one_mul] at z
        omega
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]
      exact_mod_cast main
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

end
end NoFourCircle.FirstLineGraph
