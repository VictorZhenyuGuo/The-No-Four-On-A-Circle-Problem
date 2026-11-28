import NoFourOnACircleV3_2_PairKernel
import NoFourOnACircleV3_2_FirstAverage

/-! # The doubly stochastic two-point kernel on a physical frozen line -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry RootTestVariance AxisAssignments.AllLine JointPattern.Grid FirstSource RegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

def line (n : ℕ) (d p : GridPoint) := (lineSites n d p).toFinset

def K (n : ℕ) (H : ℚ) (d u v : GridPoint) :=
  if ∃e : Dir,d=dir e then gridKernel n H v d u else 1

private theorem same {n d p x} (h : x∈lineSites n d p) : lineSites n d x=lineSites n d p := by
  have lp : parallel d p x:=of_decide_eq_true (List.mem_filter.mp h).2
  unfold lineSites;apply List.filter_congr;intro y _
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]
  unfold parallel at *;constructor <;> intro q <;> linarith only [lp,q]

theorem symmetry {n : ℕ} {d p u v : GridPoint} (H : ℚ) (hp : 2<H) (hu : u∈line n d p) (hv : v∈line n d p) :
    gridKernel n H u d v=gridKernel n H v d u := by
  let L:=lineSites n d p
  have a : u∈L:=List.mem_toFinset.mp hu
  have b : v∈L:=List.mem_toFinset.mp hv
  unfold gridKernel;rw [same a,same b,if_pos ⟨a,b⟩,if_pos ⟨b,a⟩]
  have nu:=List.idxOf_lt_length_of_mem a
  have nv:=List.idxOf_lt_length_of_mem b
  have pos:=List.length_pos_of_mem a
  unfold CyclicProjection.Kline CyclicProjection.atomNumerator CyclicProjection.residueIndicator
  rw [CyclicProjection.manuscript_kernel_indicator _ pos H hp nu nv,CyclicProjection.manuscript_kernel_indicator _ pos H hp nv nu]
  rw [show ((L.idxOf u:ℤ)-(L.idxOf v:ℤ)).natAbs=((L.idxOf v:ℤ)-(L.idxOf u:ℤ)).natAbs by omega]

private theorem size_sum {n d p} (f : GridPoint→ℚ) :
    (∑u : line n d p,f u)=sumF (lineSites n d p) f := by
  rw [Finset.sum_coe_sort]
  exact List.sum_toFinset f ((gridRows_nodup n 0 n).sublist List.filter_sublist)

private theorem line_card {n d p} : Fintype.card (line n d p)=(lineSites n d p).length := by
  rw [Fintype.card_coe];exact List.toFinset_card_of_nodup ((gridRows_nodup n 0 n).sublist List.filter_sublist)

theorem row {n d p} (H : ℚ) (hp : 2<H) (u : line n d p) :
    ∑v : line n d p,K n H d u v=(Fintype.card (line n d p):ℚ) := by
  by_cases sp : ∃e : Dir,d=dir e
  · simp only [K,if_pos sp];rw [size_sum (n:=n) (d:=d) (p:=p) (fun z=>gridKernel n H z d u),line_card]
    exact sum_in_record _ _ _ _ hp (List.mem_toFinset.mp u.property)
  · simp [K,sp]

theorem col {n d p} (H : ℚ) (hp : 2<H) (v : line n d p) :
    ∑u : line n d p,K n H d u v=(Fintype.card (line n d p):ℚ) := by
  rw [←row H hp v]
  apply Finset.sum_congr rfl;intro u _
  by_cases sp : ∃e : Dir,d=dir e
  · simp only [K,if_pos sp];exact symmetry H hp v.property u.property
  · simp [K,sp]

theorem diagonal {n d p} (H : ℚ) (hp : 2<H) (u : line n d p) : 0≤K n H d u u ∧ K n H d u u≤H := by
  by_cases sp : ∃e : Dir,d=dir e
  · simp only [K,if_pos sp];exact grid_kernel_bounds _ hp _ _ _
  · simp [K,sp];linarith

end
end NoFourCircle.FrozenLine
