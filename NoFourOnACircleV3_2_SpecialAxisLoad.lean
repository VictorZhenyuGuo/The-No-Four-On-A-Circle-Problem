import NoFourOnACircleV3_2_SpecialRanks
import NoFourOnACircleV3_2_KernelSlice
import NoFourOnACircleV3_2_ReflectionCount

/-! # The actual weighted reflection count for a special axis -/
namespace NoFourCircle.SpecialRanks
open RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid SpecialKernelSlice
open scoped BigOperators

def tag : Key→GridPoint→ℤ
  | .row,p=>p.y
  | .column,p=>p.x
  | .rising,p=>p.x-p.y
  | .falling,p=>p.x+p.y

theorem tag_eq (e : Key) (p q : GridPoint) :
    parallel (dir e) p q ↔ tag e p=tag e q := by
  cases e <;> simp [dir,tag,parallel] <;> omega

private theorem tag_range (n : ℕ) (e : Key) {p : GridPoint} (hp : p∈squarePoints n) :
    tag e p∈Finset.Ico (-(n:ℤ)) (2*(n:ℤ)) := by
  have b:=mem_rectanglePoints_iff.mp hp
  rw [Finset.mem_Ico]
  cases e <;> simp only [tag] <;> omega

private theorem same_list (n : ℕ) (e : Key) {p b : GridPoint} (h : tag e p=tag e b) :
    lineSites n (dir e) p=lineSites n (dir e) b := by
  unfold lineSites
  apply List.filter_congr; intro x _
  simp only [tag_eq,h]

private theorem sum_coords (e : Key) {c : ℤ} {p u q v : GridPoint}
    (A : Reflected (dir e) c p u) (B : Reflected (dir e) c q v)
    (h : tag e p=tag e q) : major e p+major e u=major e q+major e v := by
  obtain ⟨x,y⟩:=A
  obtain ⟨z,w⟩:=B
  cases e <;> simp [dir,parallel,tag,major] at * <;> omega

private theorem symmetric {d c p q} (h : Reflected d c p q) : Reflected d c q p :=
  ⟨by have a:=h.1;unfold parallel at *;linarith,by have a:=h.2;linarith⟩

set_option maxHeartbeats 700000 in
private theorem one_line (n : ℕ) (e : Key) (c z : ℤ) {H : ℚ} (hp : 2<H) :
    let D:=dir e
    let P:=(pairs n D c).toFinset.filter (fun a=>tag e a.1=z)
    let M:=(squarePoints n).toFinset.filter (fun q=>tag e q=z)
    ∑a∈P,gridKernel n H a.1 D a.2 ≤ (M.card:ℚ)+H := by
  classical
  let D:=dir e
  let P:=(pairs n D c).toFinset.filter (fun a=>tag e a.1=z)
  let M:=(squarePoints n).toFinset.filter (fun q=>tag e q=z)
  change (∑a∈P,gridKernel n H a.1 D a.2)≤(M.card:ℚ)+H
  by_cases ne : P.Nonempty
  · obtain ⟨b,bb⟩:=ne
    let L:=lineSites n D b.1
    let N:=L.length
    let s:=major e b.1+major e b.2-2*lower n e b.1
    let f := fun a : RootPair=>L.idxOf a.1
    have spec {a : RootPair} (ha : a∈P) := ReflectionCount.pair_mem (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
    have tags {a : RootPair} (ha : a∈P) : tag e a.1=tag e b.1 :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp bb).2.symm
    have mem {a : RootPair} (ha : a∈P) : a.1∈L ∧ a.2∈L := by
      obtain ⟨x,y,_,eq⟩:=spec ha
      have t := (tag_eq ..).mp eq.1
      constructor
      · exact List.mem_filter.mpr ⟨x,decide_eq_true ((tag_eq ..).mpr (tags ha).symm)⟩
      · exact List.mem_filter.mpr ⟨y,decide_eq_true ((tag_eq ..).mpr ((tags ha).symm.trans t.symm))⟩
    have Np : 0<N:=List.length_pos_of_mem (mem bb).1
    have intag : L.toFinset=M := by
      ext p
      simp only [L,D,M,lineSites,List.mem_toFinset,List.mem_filter,Finset.mem_filter,tag_eq,decide_eq_true_eq]
      rw [(Finset.mem_filter.mp bb).2,eq_comm (a:=z)]
    have size : N=M.card := by
      rw [←intag]; exact (List.toFinset_card_of_nodup (show L.Nodup from (gridRows_nodup n 0 n).sublist List.filter_sublist)).symm
    have val {a : RootPair} (ha : a∈P) : gridKernel n H a.1 D a.2=slab N H s (f a) := by
      obtain ⟨pa,ua⟩:=mem ha
      have ri := rank n e (spec bb).1 pa
      have rj := rank n e (spec bb).1 ua
      have eq := sum_coords e (symmetric (spec ha).2.2.2) (symmetric (spec bb).2.2.2) (tags ha)
      have jval : s-(f a:ℤ)=(L.idxOf a.2:ℤ) := by
        dsimp only [s,f,L,D];linarith only [ri,rj,eq]
      have jl : L.idxOf a.2<N := List.idxOf_lt_length_of_mem ua
      have jb : 0≤s-(f a:ℤ) ∧ s-(f a:ℤ)<(N:ℤ) := by rw [jval];omega
      have same : lineSites n D a.1=L := same_list n e (tags ha)
      unfold gridKernel slab
      rw [same,if_pos ⟨pa,ua⟩,if_pos jb,jval]
    have inj : Set.InjOn f (P:Set RootPair) := by
      intro a ha b' hb same
      have ha1 := List.idxOf_lt_length_of_mem (mem ha).1
      have hb1 := List.idxOf_lt_length_of_mem (mem hb).1
      have u := List.getElem_idxOf ha1
      have v := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem hb).1)
      change L.idxOf a.1=L.idxOf b'.1 at same
      have eq : a.1=b'.1 := by
        calc a.1 = L[L.idxOf a.1] := u.symm
             _ = L[L.idxOf b'.1] := by simp [same]
             _ = b'.1 := v
      exact Prod.ext eq (reflection_unique (dir_nonzero e) (eq ▸ symmetric (spec ha).2.2.2) (symmetric (spec hb).2.2.2))
    have sub : P.image f ⊆ Finset.range N := by
      intro i hi
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (mem ha).1)
    calc
      _ = ∑a∈P,slab N H s (f a) := Finset.sum_congr rfl (fun _ h=>val h)
      _ = ∑i∈P.image f,slab N H s i := (Finset.sum_image inj).symm
      _ ≤ ∑i∈Finset.range N,slab N H s i := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _=>slab_nonneg s Np hp (Finset.mem_range.mp hi))
      _ ≤ (M.card:ℚ)+H := (literal_slice Np hp s).trans_eq (by rw [size])
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
    linarith [show 0≤(M.card:ℚ) by positivity]

/-- The literal gridKernel sum over all ordered nonfixed roots of any
one special bisector. The constant 3 is uniform in the integer intercept. -/
theorem special_capacity (n : ℕ) (e : Key) (c : ℤ) {H : ℚ} (hp : 2<H) :
    sumF (pairs n (dir e) c) (fun a=>gridKernel n H a.1 (dir e) a.2)≤(n:ℚ)^2+3*n*H := by
  classical
  let ds:=Finset.Ico (-(n:ℤ)) (2*(n:ℤ))
  let L:=(pairs n (dir e) c).toFinset
  let B:=(squarePoints n).toFinset
  let f:=fun a : RootPair=>gridKernel n H a.1 (dir e) a.2
  have onPair : ∀a∈L,tag e a.1∈ds := fun a h=>tag_range n e (ReflectionCount.pair_mem (List.mem_toFinset.mp h)).1
  have onBoard : ∀a∈B,tag e a∈ds := fun a h=>tag_range n e (List.mem_toFinset.mp h)
  have dsize : ds.card=3*n := by dsimp [ds];rw [Int.card_Ico];omega
  have bsize : B.card=n*n := by
    change (gridRowsFrom n 0 n).toFinset.card=_
    rw [List.toFinset_card_of_nodup (gridRows_nodup n 0 n),length_gridRowsFrom]
  change ((pairs n (dir e) c).map f).sum≤_
  rw [←List.sum_toFinset _ (ReflectionCount.nodup n (dir e) c)]
  change (∑a∈L,f a)≤_
  rw [←Finset.sum_fiberwise_of_maps_to onPair]
  have card := Finset.card_eq_sum_card_fiberwise (show Set.MapsTo (tag e) (B:Set GridPoint) (ds:Set ℤ) from fun _ h=>onBoard _ h)
  calc
    _ ≤ ∑z∈ds,(((B.filter (fun q=>tag e q=z)).card:ℚ)+H) :=
      Finset.sum_le_sum (fun z _=>one_line n e c z hp)
    _ = _ := by
      rw [Finset.sum_add_distrib,←Nat.cast_sum,←card,bsize,Finset.sum_const,dsize,nsmul_eq_mul]
      push_cast
      ring

end NoFourCircle.SpecialRanks
