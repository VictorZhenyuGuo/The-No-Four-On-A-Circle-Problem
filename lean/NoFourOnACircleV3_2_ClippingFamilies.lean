import NoFourOnACircleV3_2_LineTrip
import NoFourOnACircleV3_2_AxisClipping
import NoFourOnACircleV3_2_ResourceCenters
import NoFourOnACircleV3_2_ActualChecks
import NoFourOnACircleV3_2_ClippingRate

/-! # Conditional probability of actual clipping at every queried site -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid OldHistoryClipping SecondMatching RowConditional PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

def groups {n r : ℕ} (rp : 1≤r) (H : ℚ) (hp : 2<H) (Q : List (Site n)) : List (Resources n (dirs r) H) :=
  Q.flatMap fun p=>(List.finRange (inventory r).length).flatMap fun i=>
    [emptyFamily rp H p i,occupiedFamily rp H p i,SecondAxisClipping.family n r rp H hp p i]

private theorem per_site {n r : ℕ} (rp : 1≤r) (H : ℚ) (hp : 2<H) (Q : List (Site n)) (q : Site n) (hq : q∈Q) (i : Dir r) :
    ∀t∈[emptyFamily rp H q i,occupiedFamily rp H q i,SecondAxisClipping.family n r rp H hp q i],t∈groups rp H hp Q := by
  intro t ht
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,ht⟩⟩

theorem count_groups {n r : ℕ} (rp : 1≤r) (H : ℚ) (hp : 2<H) (Q : List (Site n)) :
    (groups rp H hp Q).length=3*(inventory r).length*Q.length := by
  have per (q : Site n) (is : List (Dir r)) :
      (is.flatMap fun i=>[emptyFamily rp H q i,occupiedFamily rp H q i,SecondAxisClipping.family n r rp H hp q i]).length=3*is.length := by
    simp [Nat.mul_comm]
  induction Q with
  | nil => simp [groups]
  | cons q Q ih =>
    change (_++groups rp H hp Q).length=_
    rw [List.length_append,per,List.length_finRange,ih,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem window_radius {n : ℕ} (w : Window n) (hn : 1≤n) : (R n)^2≤n := by
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have Bn : B n≤n := by exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  have b:=w.rank;omega

private theorem line_limits {n r : ℕ} (rp : 1≤r) (rn : r^2≤n) (H μ σ gap : ℚ)
    (hp : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1)
    (q : Site n) (i : Dir r) (v : Option GridPoint)
    (recOK : ∀u,v=some u→u∈lineSites n (point (direction r i)) (label q))
    (slack : centerError (dirs r) H+gap≤σ*(coeff r (slot 0 i)*n)) :
    (lineTestFor rp H q i v).center n (dirs r) μ+gap≤(1+σ)*coeff r (slot 0 i)*n := by
  let d:=point (direction r i)
  let m:=if d∈four then v else none
  have seen : ∀u,m=some u→u∈lineSites n d (label q) := by
    intro u h;dsimp only [m] at h;split at h
    · exact recOK _ h
    · cases h
  have props:=Finset.mem_filter.mp (direction_mem r i)
  have lo : 1≤heightOf d := by
    by_contra! z
    have zx : (direction r i).1=0 := Int.natAbs_eq_zero.mp (by dsimp [heightOf,height,d,point] at z;omega)
    have zy : (direction r i).2=0 := Int.natAbs_eq_zero.mp (by dsimp [heightOf,height,d,point] at z;omega)
    have f:=props.2.1; simp [forward,zx,zy] at f
  have hi : heightOf d≤n := ((mem_box ..).mp props.1).trans (by nlinarith only [Nat.mul_le_mul_left r rp,rn])
  have t:=line_center d (label q) (frame rp d (listed i)) (dirs r) m μ H hp mp nm mh dirs_nonzero props.2.2 lo hi seen
  have eq : lineQuota d=coeff r (slot 0 i) := by simp [lineQuota,coeff,slot,heightOf,d,point]
  rw [eq] at t
  change (GridTest.line (label q) d (frame rp d (listed i)) m).center n (dirs r) μ+gap≤_
  linarith only [t,slack]

theorem clipping_covered {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label=o.toFinset) (legal : compatible n (dirs (R n)).toFinset o.toFinset)
    (Q : List (Site n)) (H μ σ gap : ℚ) (hp : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1)
    (dummy : ∀i : Dir (R n), W H≤(1+σ)*coeff (R n) (slot 1 i)*n)
    (slack : ∀i : Role (R n),centerError (dirs (R n)) H+gap≤σ*(coeff (R n) i*n))
    (bad : clippedAt old H σ Q=true) : (groups w.positiveR H hp Q).any (fun g=>g.trips μ gap o)=true := by
  obtain ⟨q,hq,b⟩:=List.any_eq_true.mp bad
  obtain ⟨out,miss⟩:=of_decide_eq_true b
  have cq : q∈candidates old := List.mem_filter.mpr ⟨List.mem_finRange q,decide_eq_true out⟩
  have miss' : ¬((G₂ n old).verticesOf q).all (fun v=>decide (weightLoad (G₂ n old) (candidates old) (rootWeight H old) v≤
      (1+σ)*coeff (R n) ((G₂ n old).vertexType v)*n))=true := by
    intro all; exact miss (List.mem_filter.mpr ⟨cq,all⟩)
  obtain ⟨v,hv,over⟩ : ∃v∈(G₂ n old).verticesOf q, (1+σ)*coeff (R n) ((G₂ n old).vertexType v)*n <
      weightLoad (G₂ n old) (candidates old) (rootWeight H old) v := by
    by_contra! h;apply miss';exact List.all_eq_true.mpr (fun v hv=>decide_eq_true (h v hv))
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  have id (k : Role (R n)) (p : Site n) : (G₂ n old).vertexType (vertex k p)=k := by
    change (finProdFinEquiv.symm (finProdFinEquiv (k,p))).1=k
    rw [Equiv.symm_apply_apply]
  rw [id] at over
  obtain ⟨⟨k,i⟩,rfl⟩:=finProdFinEquiv.surjective j
  have trip := per_site w.positiveR H hp Q q hq i
  apply List.any_eq_true.mpr
  fin_cases k
  · change _ < loadAt old H q (slot 0 i) at over
    rcases line_trips w.positiveR old o image legal q out i H μ σ gap hp
      (fun v recOK=>line_limits w.positiveR (window_radius w hn) H μ σ gap hp mp nm mh _ _ v recOK (slack _)) over with left|right
    · exact ⟨_,trip _ (by simp),left⟩
    · exact ⟨_,trip _ (by simp),right⟩
  · have u0 : H^2≤H^5 := pow_le_pow_right₀ (by linarith) (by decide)
    have u1 : H≤H^5 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith:1≤H) (show 1≤5 by decide)
    have u2 : 0≤(dirs (R n)).length*(H^5:ℚ) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have margin := slack (slot 1 i)
    unfold centerError at margin
    have good:=SecondAxisClipping.overload_trips w.positiveR (window_radius w hn) old o image legal q i H μ σ gap hp
      mp nm mh (dummy i) (by linarith only [margin,u0,u1,u2,show 0≤H by linarith])
      over
    exact ⟨_,trip _ (by simp),good⟩
end
end NoFourCircle.SecondGraph
