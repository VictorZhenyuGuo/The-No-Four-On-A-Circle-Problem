import NoFourOnACircleV3_2_SpecialAxisLoad
import NoFourOnACircleV3_2_FrozenFactors
/-! # Uniform deterministic centres for the actual clipping tests -/
namespace NoFourCircle.OldHistoryClipping
open FirstLineGraph FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid
open scoped BigOperators
noncomputable section

def heightOf (d : GridPoint) := height (d.x,d.y)
def lineQuota (d : GridPoint) : ℚ := min 1 (4/(heightOf d:ℚ))
def axisQuota (d : GridPoint) : ℚ := min 1 (8/(heightOf d:ℚ)^2)
def centerError (heavy : List GridPoint) (H : ℚ) := 330*(1+(heavy.length:ℚ))*H^5

theorem length_capacity {n : ℕ} (base d : GridPoint) (pn : Int.gcd d.x d.y=1)
    (hlo : 1≤heightOf d) (hhi : heightOf d≤n) :
    ((lineSites n d base).length:ℚ) ≤ lineQuota d*(n:ℚ) := by
  let xs:=lineSites n d base
  let v:=(d.x,d.y)
  let h:=heightOf d
  have cap : xs.length≤(n-1)/h+1 := by
    by_cases ne : xs.toFinset.Nonempty
    · obtain ⟨a,ha⟩:=ne
      have geo {q} (hq : q∈xs.toFinset) := (List.mem_filter.mp (List.mem_toFinset.mp hq))
      obtain ⟨i,hi⟩:=(board_label n _).mp (geo ha).1
      have incl : xs.toFinset ⊆ (fiber v i).image label := by
        intro q hq
        obtain ⟨j,hj⟩:=(board_label n _).mp (geo hq).1
        refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hj⟩
        have a1:=of_decide_eq_true (geo ha).2
        have b1:=of_decide_eq_true (geo hq).2
        rw [←hi] at a1
        rw [←hj] at b1
        unfold parallel label point at a1 b1
        dsimp only [intercept,v] at *
        linarith only [a1,b1]
      have nd : xs.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
      rw [←List.toFinset_card_of_nodup nd]
      exact ((Finset.card_le_card incl).trans Finset.card_image_le).trans (fiber_card v pn i)
    · have z : xs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun q hq=>ne ⟨q,List.mem_toFinset.mpr hq⟩)
      simp [z]
  have hn : 1≤n := hlo.trans hhi
  have hp : (0:ℚ)<h := by exact_mod_cast (show 0<h by exact hlo)
  rw [lineQuota,min_mul_of_nonneg _ _ (Nat.cast_nonneg n),one_mul]
  apply le_min
  · exact_mod_cast (show xs.length≤n by have := Nat.div_le_self (n-1) h;omega)
  · change (xs.length:ℚ)≤4/(h:ℚ)*n
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have mult:=Nat.mul_le_mul_right h cap
    rw [Nat.add_mul,one_mul] at mult
    exact_mod_cast (show xs.length*h≤4*n by have:=Nat.div_mul_le_self (n-1) h;change h≤n at hhi;omega)

theorem center_error_dominates (m : ℕ) {H : ℚ} (hh : 2<H) :
    320*(m:ℚ)*H^5+4*H^2+3*H ≤ 330*(1+(m:ℚ))*H^5 := by
  have hh1 : 1≤H := by linarith
  have sq:=pow_le_pow_right₀ hh1 (by decide : 2≤5)
  have lin := le_self_pow₀ hh1 (by decide : (5:ℕ)≠0)
  have tail:=mul_nonneg (Nat.cast_nonneg m : (0:ℚ)≤m) (pow_nonneg (by linarith : 0≤H) 5)
  linarith only [sq,lin,tail,pow_nonneg (show 0≤H by linarith) 5]

private theorem abs_floor {x y C : ℚ} (h : absRat (x-y)≤C) : x≤y+C := by
  unfold absRat at h
  split at h <;> linarith

theorem line_center {n : ℕ} (d base : GridPoint) (frame : FreeDirections d) (heavy : List GridPoint)
    (mark : Option GridPoint) (μ H : ℚ) (hp : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (tiny : μ*H≤1)
    (nz : ∀v∈heavy,v.x≠0 ∨ v.y≠0) (pn : Int.gcd d.x d.y=1)
    (hlo : 1≤heightOf d) (hhi : heightOf d≤n) (recOK : ∀u,mark=some u→u∈lineSites n d base) :
    (GridTest.line (H:=H) base d frame mark).center n heavy μ≤lineQuota d*n+centerError heavy H := by
  have c:=abs_floor (either_line_center n base d frame.factors heavy mark hp mp nm tiny frame.nonzero frame.dim
    frame.independent frame.nz nz recOK)
  have s:=length_capacity base d pn hlo hhi
  have u:=center_error_dominates heavy.length hp
  have g:=mul_nonneg (Nat.cast_nonneg heavy.length : (0:ℚ)≤heavy.length) (pow_nonneg (show 0≤H by linarith) 5)
  change proxy _ μ≤_
  have cap : ((lineSites n d base).length:ℚ)+(256*(heavy.length:ℚ)*H^5+4*H^2)≤lineQuota d*n+centerError heavy H := by
    unfold centerError; linarith only [s,u,g,show 0≤H by linarith]
  cases mark <;> exact c.trans cap

theorem axis_center {n : ℕ} (d : GridPoint) (c : ℤ) (frame : FreeDirections d) (heavy : List GridPoint)
    (μ H : ℚ) (hp : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (tiny : μ*H≤1)
    (nz : ∀v∈heavy,v.x≠0 ∨ v.y≠0) (pn : Int.gcd d.x d.y=1) (size : (heightOf d)^2≤n)
    (own : RootPair→ℚ) (bounded : ∀r,0≤own r ∧ own r≤H)
    (canonical : (own=fun _=>1) ∨ ∃e : Dir, d=dir e ∧ own=fun r=>gridKernel n H r.1 d r.2) :
    (GridTest.axis d c frame own bounded).center n heavy μ≤axisQuota d*n+centerError heavy H := by
  have t:=abs_floor (actual_axis_center n d c frame.factors heavy own hp mp nm tiny frame.nonzero frame.dim frame.independent
    frame.transverse frame.nz nz bounded)
  have pos : 0≤axisQuota d := by unfold axisQuota;positivity
  have u:=center_error_dominates heavy.length hp
  have b : μ*sumF (pairs n d c) own≤axisQuota d*n+3*H := by
    rcases canonical with rfl|⟨e,rfl,rfl⟩
    · have eq : sumF (pairs n d c) (fun _=>1)=((pairs n d c).length:ℚ) := by simp [sumF]
      rw [eq]
      have a:=mul_le_mul_of_nonneg_left (ReflectionCount.ordinary_capacity d c pn size) mp
      have g:=mul_le_mul_of_nonneg_right nm (mul_nonneg pos (Nat.cast_nonneg n))
      change μ*_≤μ*(axisQuota d*_) at a
      linarith only [a,g,show 0≤H by linarith]
    · have sq : axisQuota (dir e)=1 := by cases e <;> norm_num [axisQuota,heightOf,height,dir]
      rw [sq]
      have a:=mul_le_mul_of_nonneg_left (SpecialRanks.special_capacity n e c hp) mp
      have g:=mul_le_mul_of_nonneg_right nm (show (0:ℚ)≤n by positivity)
      have h:=mul_le_mul_of_nonneg_right nm (show 0≤H by linarith)
      linarith only [a,g,h]
  change proxy _ μ≤_
  dsimp only [centerError]
  linarith only [t,b,u]

end
end NoFourCircle.OldHistoryClipping
