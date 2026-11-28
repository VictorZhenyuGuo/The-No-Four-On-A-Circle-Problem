import NoFourOnACircleV3_2_LocalProbeLoss
import NoFourOnACircleV3_2_AxisClipping

/-! # Removing probe exceptions from the independent reference sum

Process an ordered family of queries from left to right. At the first
unintended incidence a reflected endpoint lies on a heavy line through
a previously specified endpoint. Along later queries all unrestricted
mass is summed, including configurations containing reflection cycles. -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoAxisRoots AxisVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

def independent (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) : List Axis→ℚ
  | [] => 1
  | a::as => (∑e∈base a,w a e)*independent base w as

def regular (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) (D : Finset Direction) (T : Finset Site) : List Axis→ℚ
  | [] => 1
  | a::as => ∑e∈base a,if nearPins D T e then 0 else w a e*regular base w D (T∪ends e) as

private theorem nonnegative (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) (pos : ∀a,∀e∈base a,0≤w a e)
    (D : Finset Direction) (T : Finset Site) (A : List Axis) : 0≤regular base w D T A := by
  induction A generalizing T with
  | nil => exact zero_le_one
  | cons a as ih =>
    exact Finset.sum_nonneg (fun e he=>by split <;> first | exact le_rfl | exact mul_nonneg (pos a e he) (ih _))

private theorem upper (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) (V : ℚ) (vp : 0≤V)
    (pos : ∀a,∀e∈base a,0≤w a e) (total : ∀a,∑e∈base a,w a e≤V) (D : Finset Direction) (T : Finset Site) (A : List Axis) :
    regular base w D T A≤ independent base w A ∧ independent base w A≤V^A.length := by
  induction A generalizing T with
  | nil => simp [regular,independent]
  | cons a as ih =>
    have ip : 0≤ independent base w as := (nonnegative base w pos D T as).trans (ih T).1
    refine ⟨?_,?_⟩
    · simp only [regular,independent,Finset.sum_mul]
      exact Finset.sum_le_sum (fun e he=>by split <;> first | exact mul_nonneg (pos a e he) ip | exact mul_le_mul_of_nonneg_left (ih _).1 (pos a e he))
    · rw [independent,List.length_cons,pow_succ,mul_comm (V^as.length)]
      exact mul_le_mul (total a) (ih T).2 ip vp

/-- General first-exception recurrence. Each new successful probe adds
two sites to the list of anchors, hence the quadratic rather than
exponential combinatorial loss. -/
theorem independent_loss (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) (D : Finset Direction)
    (V x : ℚ) (v1 : 1≤V) (xp : 0≤x)
    (pos : ∀a,∀e∈base a,0≤w a e) (total : ∀a,∑e∈base a,w a e≤V)
    (bad : ∀a,∀T : Finset Site, ∑e∈(base a).filter (nearPins D T),w a e≤x*T.card)
    (T : Finset Site) (A : List Axis) :
    |independent base w A-regular base w D T A| ≤ x*A.length*(T.card+2*A.length)*V^A.length := by
  let m:=independent base w
  let r:=regular base w D
  have vp:=zero_le_one.trans v1
  have dom (T) (A) := upper base w V vp pos total D T A
  rw [abs_of_nonneg (sub_nonneg.mpr (dom T A).1)]
  induction A generalizing T with
  | nil => simp [independent,regular]
  | cons a as ih =>
    let k:ℚ:=as.length
    let L:=V^as.length
    let Z:=x*k*(T.card+2+2*k)*L
    have k0 : 0≤k:=Nat.cast_nonneg _
    have l0 : 0≤L:=pow_nonneg vp _
    have z0 : 0≤Z:=by dsimp [Z];positivity
    have Tsize (e : Chord) : ((T∪ends e).card:ℚ)≤T.card+2 := by
      exact_mod_cast ((Finset.card_union_le T (ends e)).trans (Nat.add_le_add_left (Finset.card_le_two) T.card))
    have localBound (e : Chord) : m as-r (T∪ends e) as≤Z := by
      apply (ih (T∪ends e)).trans
      dsimp only [Z,k,L]
      gcongr
      exact Tsize e
    have each (e) (he : e∈base a) : w a e*m as-(if nearPins D T e then 0 else w a e*r (T∪ends e) as) ≤
        (if nearPins D T e then w a e*L else 0)+w a e*Z := by
      by_cases b : nearPins D T e
      · rw [if_pos b,if_pos b,sub_zero]
        exact (mul_le_mul_of_nonneg_left (dom T as).2 (pos a e he)).trans (le_add_of_nonneg_right (mul_nonneg (pos a e he) z0))
      · rw [if_neg b,if_neg b,zero_add,←mul_sub]
        exact mul_le_mul_of_nonneg_left (localBound e) (pos a e he)
    change (∑e∈base a,w a e)*m as-(∑e∈base a,if nearPins D T e then 0 else w a e*r (T∪ends e) as)≤_
    rw [Finset.sum_mul,←Finset.sum_sub_distrib]
    apply (Finset.sum_le_sum each).trans
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_mul,←Finset.sum_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_right (bad a T) l0) (mul_le_mul_of_nonneg_right (total a) z0)).trans
    have bigger := mul_le_mul_of_nonneg_left v1 (mul_nonneg (mul_nonneg xp (Nat.cast_nonneg T.card)) l0)
    have step : x*T.card*L≤x*T.card*L*V := by linarith only [bigger]
    have spare : 0≤2*x*L*V:=by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    dsimp only [Z,k,L] at step spare ⊢
    nlinarith only [step,spare]

/-- Independent product with the manuscript's actual rank kernels.
The old site is the first endpoint of a chord, the new root the second. -/
def chordWeight (n : ℕ) (H α β : ℚ) (normal : Axis→GridPoint) (a : Axis) (g : Chord) : ℚ :=
  (α*β*SecondAxisClipping.own n H (normal a) (FirstSource.point g.2,FirstSource.point g.1))/(n:ℚ)^2

theorem paper_formal_loss (n : ℕ) (np : 1≤n) (H α β : ℚ) (hp : 2<H)
    (ai : 0≤α ∧ α≤1) (bi : 0≤β ∧ β≤1) (normal : Axis→GridPoint)
    (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (T : Finset Site) (A : List Axis) :
    let b:=reflectedPairs (grid n) heavy
    let w:=chordWeight n H α β normal
    |independent b w A-regular b w D T A|≤
      (4*(1+D.card:ℚ)*H/n)*A.length*(T.card+2*A.length)*H^A.length := by
  intro b w
  have n1 : (1:ℚ)≤n:=by exact_mod_cast np
  have nn : (0:ℚ)<n:=by linarith
  have h0 : 0≤H:=by linarith
  let z:=H/(n:ℚ)^2
  have zp : 0≤z:=by dsimp [z]; positivity
  have ab := mul_le_mul ai.2 bi.2 bi.1 zero_le_one
  have per (a g) : 0≤w a g ∧ w a g≤z := by
    have ⟨fp,fc⟩:=SecondAxisClipping.own_valid n H hp (normal a) (FirstSource.point g.2,FirstSource.point g.1)
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg ai.1 bi.1) fp) (sq_nonneg _),
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (by simpa using ab) fp).trans (by simpa using fc)) (sq_nonneg _)⟩
  have sum_cap (a) (S : Finset Chord) : (∑g∈S,w a g)≤S.card*z := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) (fun g _=> (per a g).2)
  apply independent_loss b w D H (4*(1+D.card:ℚ)*H/n) (by linarith) (by positivity) (fun a g _=>(per a g).1) _ _ T A
  · intro a
    have c : ((b a).card:ℚ)≤(n:ℚ)^2:=by exact_mod_cast (pair_count (grid n) heavy a).trans (grid_card n)
    exact (sum_cap a _).trans ((mul_le_mul_of_nonneg_right c zp).trans_eq (by dsimp [z];field_simp))
  · intro a S
    have cnt : (((b a).filter (nearPins D S)).card:ℚ)≤S.card*(4*(1+D.card*n:ℚ)):=by exact_mod_cast near_count n heavy a D nz S
    have relax : 1+(D.card:ℚ)*n≤(1+D.card:ℚ)*n:=by linarith only [n1]
    apply (sum_cap a _).trans ((mul_le_mul_of_nonneg_right cnt zp).trans _)
    calc
      _ ≤ (S.card:ℚ)*(4*((1+D.card:ℚ)*n))*z := by gcongr
      _ = _ := by dsimp [z];field_simp

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
