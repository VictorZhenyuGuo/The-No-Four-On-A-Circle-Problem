import NoFourOnACircleV3_2_ProjectionKernel
import NoFourOnACircleV3_2_ProjectionCoordinates

/-! # The physical two-mark kernel on a single special line -/
namespace NoFourCircle.SpecialProjection
open CyclicProjection SpecialRanks RootTestGeometry JointPattern.Grid PaperPattern.Rejection
open AxisAssignments.AllLine ThirdLayer.SquareReference TwoColourPopulation
open scoped BigOperators
noncomputable section

def rankWeight (n : ℕ) (a b H : ℚ) (drop : Bool) (N : ℕ) (i j : ℤ) : ℚ :=
  let l:=halfBand N H
  let k:=Kline N l (i-j)
  if drop then k else (a+b-a*b*((N:ℚ)/n))*k+a*b*((N:ℚ)/n)*J N l i j

def mass (n : ℕ) (a b H : ℚ) (drop : Bool) (s N : ℕ) :=
  let t:=(s:ℤ)-((n-N:ℕ):ℤ)
  if drop then singleMass N (halfBand N H) (cyclicDistinctAt N t) else lineProjected N (halfBand N H) t a b ((N:ℚ)/n)

theorem rank_slice (n : ℕ) (a b H : ℚ) (hh : 2<H) (drop : Bool) (s N : ℕ) :
    slice N ((s:ℤ)-((n-N:ℕ):ℤ)) drop (rankWeight n a b H drop N)=mass n a b H drop s N := by
  by_cases h:N=0
  · subst N;cases drop <;> simp [mass,lineProjected,singleMass,pairMass,slice]
  have hp:0<N:=Nat.pos_of_ne_zero h
  let t:=(s:ℤ)-((n-N:ℕ):ℤ)
  cases drop with
  | true=>exact literal_K hp hh t true
  | false=>
    change _=lineProjected N (halfBand N H) t a b _
    unfold lineProjected
    rw [←show slice N t false (fun i j=>Kline N (halfBand N H) (i-j))=singleMass N (halfBand N H) (cyclicAt N t) from literal_K hp hh t false,←literal_J hp hh t]
    unfold slice;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;simp [rankWeight,t];split_ifs <;> ring

private theorem ranks {α : Type*} [DecidableEq α] (L : List α) (nd : L.Nodup) : L.map L.idxOf=List.range L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨off,rest⟩:=List.nodup_cons.mp nd
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,List.idxOf_cons_self,←ih rest,List.map_map]
    congr 1;apply List.map_congr_left;intro q hq
    have ne : a≠q:=fun eq=>off (eq ▸hq)
    simp [ne]

private theorem same {n e p q} (along:parallel (dir e) p q) : lineSites n (dir e) q=lineSites n (dir e) p := by
  apply List.filter_congr;intro x _;simp only [tag_eq,(tag_eq ..).mp along]

private theorem self {n e p} (hp:p∈squarePoints n) : p∈lineSites n (dir e) p := List.mem_filter.mpr ⟨hp,by simp [parallel]⟩

theorem physical_weight {c n} (E : Construction c n) (e : Key) (drop : Bool) {p q} (hp:p∈squarePoints n) (hq:q∈lineSites n (dir e) p) :
    (if drop then gridKernel n E.H p (dir e) q else partnerDensity E (dir e) p q)=
      rankWeight n E.α E.β E.H drop (size n e (address n e p)) (rankOn n e p) (rankOn n e q) := by
  let d:=dir e
  let L:=lineSites n d p
  let N:=L.length
  let l:=halfBand N E.H
  let k (z v : GridPoint):=Kline N l ((L.idxOf z:ℤ)-(L.idxOf v:ℤ))
  have pp : p∈L:=self hp
  have all (z v : GridPoint) (hz:z∈L) (hv:v∈L) : gridKernel n E.H z d v=k z v := by
    have eq:=same (n:=n) (e:=e) (of_decide_eq_true (List.mem_filter.mp hz).2)
    unfold gridKernel;change (if z∈lineSites n d z ∧ v∈lineSites n d z then _ else _)=_
    rw [eq,if_pos ⟨hz,hv⟩]
  have kk:=all p q pp hq
  rw [←coord_size n e hp,←coord_rank n e hp pp,←coord_rank n e hp hq]
  cases drop with
  | true => exact kk
  | false =>
    change _=(_)*k p q+_*J N l (L.idxOf p) (L.idxOf q)
    simp only [Bool.false_eq_true,if_false]
    unfold partnerDensity
    have jj : ((L.map (fun v=>gridKernel n E.H p d v*gridKernel n E.H v d q)).sum/(N:ℚ))=J N l (L.idxOf p) (L.idxOf q) := by
      unfold J;congr 1
      rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range,←ranks L ((gridRows_nodup n 0 n).sublist List.filter_sublist),List.map_map]
      congr 1;apply List.map_congr_left;intro v hv;rw [all p v pp hv,all v q hv hq];rfl
    change (_)*gridKernel n E.H p d q+_*((L.map (fun v=>gridKernel n E.H p d v*gridKernel n E.H v d q)).sum/(N:ℚ))=_
    rw [kk,jj]

end
end NoFourCircle.SpecialProjection
