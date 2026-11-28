import NoFourOnACircleV3_2_TableReferenceMass
import NoFourOnACircleV3_2_OrdinaryCancellation

/-! # The full-mark response and the actual square's double stochasticity -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstLineGraph FirstDirections PaperScale
open RootTestGeometry AxisAssignments.AllLine FrozenLine MergedRootLines CyclicProjection LineRecords
open scoped BigOperators
noncomputable section

private theorem member {c n} {E : Construction c n} {d p u} (h:u∈(model E).line d p) : point u∈line n (point d) (point p) := by
  obtain ⟨b,a⟩:=List.mem_filter.mp h
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨grid_point (Finset.mem_toList.mp b),a⟩)

theorem stochastic {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) {u} (hu:u∈(model E).line d p) :
    average ((model E).line d p) ((model E).K d u)=1 ∧ average ((model E).line d p) (fun v=>(model E).K d v u)=1 := by
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp hd
  change direction (R n) i=d at eq;subst d
  let d:=direction (R n) i
  let L:=line n (point d) (point p)
  let U:L:=⟨_,member hu⟩
  have N:(Fintype.card L:ℚ)≠0:=Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨U⟩).ne'
  have norm (g:Site→ℚ) : average ((model E).line d p) g=(∑v:L,g (loc v.val))/(Fintype.card L:ℚ) := by rw [average,total_line_sum,line_cardinal]
  have left (v:L) : (model E).K d u (loc v.val)=FrozenLine.K n E.H (point d) U v :=ref_kernel E i p U v
  have right (v:L) : (model E).K d (loc v.val) u=FrozenLine.K n E.H (point d) v U :=ref_kernel E i p v U
  constructor
  · rw [norm,Finset.sum_congr rfl (fun v _=>left v),FrozenLine.row E.H E.width U];exact div_self N
  · rw [norm,Finset.sum_congr rfl (fun v _=>right v),FrozenLine.col E.H E.width U];exact div_self N

theorem full_mark_mean {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) (hp:p∈grid n) :
    let m:=model E
    expectation (m.line d p) (E.α*m.lambda d p) (E.β*m.lambda d p) (m.K d) (response (m.K d p))=1 := by
  have pp : p∈(model E).line d p :=List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp,by simp [aligned]⟩
  exact response_mean _ _ _ _ _ (stochastic E d p hd pp).1 (fun _ hu=>(stochastic E d p hd hu).1) (fun _ hu=>(stochastic E d p hd hu).2)

theorem maximal_diagonal {c n} (E : Construction c n) (d p u : Site) (hp : p∈grid n) :
    1≤(model E).K d p p ∧ (model E).K d p u≤(model E).K d p p := by
  by_cases sp:special d=true
  · let L:=lineSites n (point d) (point p)
    let N:=L.length
    let l:=halfBand N E.H
    have pp:point p∈L:=List.mem_filter.mpr ⟨grid_point hp,by simp [parallel]⟩
    have np:0<N:=List.length_pos_of_mem pp
    have hi:=List.idxOf_lt_length_of_mem pp
    have sep:=halfBand_separated N np E.H E.width
    have wp : (0:ℚ)<width l:=by unfold width;positivity
    have sz : width l≤(N:ℚ):=by
      have k:2*l+1≤N:=by omega
      unfold width;exact_mod_cast k
    have val : (model E).K d p p=(N:ℚ)/width l:=by
      change (if special d then gridKernel n E.H (point p) (point d) (point p) else 1)=_
      rw [if_pos sp];unfold gridKernel;rw [if_pos ⟨pp,pp⟩];unfold Kline atomNumerator residueIndicator
      rw [manuscript_kernel_indicator _ np _ E.width hi hi];simp [N,l,L]
    rw [val];refine ⟨(one_le_div wp).mpr sz,?_⟩
    change (if special d then gridKernel n E.H (point p) (point d) (point u) else 1)≤_
    rw [if_pos sp];unfold gridKernel;dsimp only
    split
    next on=>unfold Kline atomNumerator residueIndicator
             rw [manuscript_kernel_indicator _ np _ E.width hi (List.idxOf_lt_length_of_mem on.2)];split <;> simp [N,l,L];positivity
    next =>positivity
  · simp [Model.K,sp]

end
end NoFourCircle.ThirdLayer.SquareReference
