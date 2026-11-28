import NoFourOnACircleV3_2_FrozenFactors

/-! # Actual line-slot load versus the frozen-record line variance test -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid OldHistoryClipping SecondMatching
noncomputable section
attribute [local instance] Classical.propDecidable

theorem listed {r : ℕ} (i : Dir r) : point (direction r i)∈dirs r := List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩

def lineTestFor {n r : ℕ} (rp : 1≤r) (H : ℚ) (q : Site n) (i : Dir r) (mark : Option GridPoint) : GridTest H :=
  let d:=point (direction r i)
  .line (label q) d (frame rp d (listed i)) (if d∈four then mark else none)

theorem line_partner {n : ℕ} (old : Finset (Site n)) (d : ℤ×ℤ) (p q : Site n)
    (pout : p∉old) (qout : q∉old) (aligned : intercept d p=intercept d q) :
    partner old d p=partner old d q := by
  have same : oldCandidates old d p=oldCandidates old d q := by
    ext x
    simp only [oldCandidates,Finset.mem_filter,aligned]
    by_cases hx : x∈old
    · simp [hx,show x≠p from fun e=>pout (e ▸ hx),show x≠q from fun e=>qout (e ▸ hx)]
    · simp [hx]
  simp only [partner,same]

def loadAt {n r : ℕ} (old : Finset (Site n)) (H : ℚ) (q : Site n) (i : Role r) :=
  weightLoad (secondGraph r old) (candidates old) (rootWeight H old) (vertex i (key r old i q))

def activeSites {n r : ℕ} (old : Finset (Site n)) (q : Site n) (i : Role r) :=
  (candidates old).filter (fun p=>decide (key r old i p=key r old i q))

theorem load_sites {n r : ℕ} (old : Finset (Site n)) (H : ℚ) (q : Site n) (i : Role r) :
    loadAt old H q i=sumF (activeSites old q i) (rootWeight H old) := by
  have iff (p : Site n) : vertex i (key r old i q)∈(secondGraph r old).verticesOf p ↔ key r old i p=key r old i q := by
    change vertex i (key r old i q)∈(graph (key r old)).verticesOf p ↔ _
    rw [incident];simp only [vertex,Equiv.symm_apply_apply]
  unfold loadAt weightLoad meanLoad activeSites sumF
  simp only [decide_eq_true_eq,iff]
  generalize candidates old=xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : key r old i p=key r old i q <;> simp [h,ih]

theorem contribute {α β : Type} [DecidableEq β] (xs : List α) (ys : List β) (f : α→β)
    (a : α→ℚ) (b : β→ℚ) (ndx : (xs.map f).Nodup) (ndy : ys.Nodup)
    (inc : ∀x∈xs,f x∈ys) (cost : ∀x∈xs,a x≤b (f x)) (pos : ∀y∈ys,0≤b y) :
    sumF xs a≤sumF ys b := by
  unfold sumF
  have subset : (xs.map f).toFinset⊆ys.toFinset := by
    intro y hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact List.mem_toFinset.mpr (inc _ hx)
  have extra := Finset.sum_le_sum_of_subset_of_nonneg (f:=b) subset
    (fun y hy _=>pos y (List.mem_toFinset.mp hy))
  rw [List.sum_toFinset _ ndx,List.sum_toFinset _ ndy,List.map_map] at extra
  apply LE.le.trans _ extra
  clear subset extra inc ndx
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_le_add (cost x (.head _)) (ih (fun z hz=>cost z (List.mem_cons_of_mem _ hz)))

theorem free_nonneg {n : ℕ} (old : Finset (Site n)) (o : List GridPoint) (image : old.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds)
    (p : GridPoint) (board : p∈squarePoints n) (d : GridPoint) (H : ℚ) (hp : 2<H) (u : GridPoint) :
    0≤products (fun e=>1+lineMoment n (fun r=>gridKernel n H r.1) o (p,u) e) (free d) := by
  obtain ⟨x,rfl⟩:=(board_label n p).mp board
  have fact (e : GridPoint) (he : e∈four) : 0≤1+lineMoment n (fun r=>gridKernel n H r.1) o (label x,u) e := by
    rw [←factor_moment old o image ds legal sp _ e he H u]
    unfold dirFactor rootFactor
    split
    · norm_num
    · exact (grid_kernel_bounds n hp _ _ _).1
  generalize eq : free d=xs
  have sub : ∀e∈xs,e∈four := eq ▸ (fun e he=>(List.mem_filter.mp he).1)
  clear eq
  induction xs with
  | nil => exact zero_le_one
  | cons e xs ih => exact mul_nonneg (fact e (sub _ (.head _))) (ih (fun x hx=>sub x (List.mem_cons_of_mem _ hx)))

theorem line_load {n r : ℕ} (rp : 1≤r) (old : Finset (Site n)) (o : List GridPoint) (image : old.image label=o.toFinset)
    (legal : compatible n (dirs r).toFinset o.toFinset) (q : Site n) (qout : q∉old) (i : Dir r) (H : ℚ) (hp : 2<H) :
    loadAt old H q (slot 0 i) ≤
      (lineTestFor rp H q i ((partner old (direction r i) q).map label)).value n o := by
  let a:=direction r i
  let d:=point a
  let xs:=activeSites old q (slot 0 i)
  let ys:=lineSites n d (label q)
  let record:=if d∈four then (partner old a q).map label else none
  let own:=ownMark n H d record
  let val:=(fun y=>own y*products (fun e=>1+lineMoment n (fun r=>gridKernel n H r.1) o (y,y) e) (free d))
  have sp (e) : dir e∈(dirs r).toFinset := List.mem_toFinset.mpr (dirs_special rp e)
  have aligned {p : Site n} (h : p∈xs) : intercept a p=intercept a q := (line_key old i p q).mp (of_decide_eq_true (List.mem_filter.mp h).2)
  have absent {p : Site n} (h : p∈xs) : p∉old := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
  have ndd : xs.Nodup := ((List.nodup_finRange _).sublist List.filter_sublist).sublist List.filter_sublist
  have inc (p) (h : p∈xs) : label p∈ys := by
    apply List.mem_filter.mpr
    refine ⟨(board_label n _).2 ⟨p,rfl⟩,decide_eq_true ?_⟩
    have eq:=aligned h
    dsimp only [d,point,parallel,label]
    unfold intercept at eq
    linarith only [eq]
  rw [load_sites]
  change sumF xs (rootWeight H old)≤sumF ys val
  apply contribute xs ys label _ _ (ndd.map label_inj) ((gridRows_nodup n 0 n).sublist List.filter_sublist) inc
  · intro p he
    apply le_of_eq
    rw [factored_root old o image (dirs r).toFinset legal sp p d H (label p)]
    apply congrArg (·*products (fun e=>1+lineMoment n (fun r=>gridKernel n H r.1) o (label p,label p) e) (free d))
    by_cases hd : d∈four
    · simp only [if_pos hd,own,record,dirFactor,rootFactor]
      change (match partner old a p with | none=>1 | some u=>gridKernel n H (label p) d (label u))=_
      rw [line_partner old a p q (absent he) qout (aligned he)]
      cases y : partner old a q <;> rfl
    · simp [hd,own,record,ownMark]
  · intro y hy
    have positive : 0≤own y := by
      dsimp only [own,ownMark]
      cases record with
      | none => exact zero_le_one
      | some u => exact (grid_kernel_bounds n hp _ _ _).1
    exact mul_nonneg positive (free_nonneg old o image _ legal sp y (List.mem_filter.mp hy).1 d H hp y)
end
end NoFourCircle.SecondGraph
