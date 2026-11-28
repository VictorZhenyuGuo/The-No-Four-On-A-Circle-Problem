import NoFourOnACircleV3_3_HostSingleSlices
import NoFourOnACircleV3_3_HostPaperRecordEncoding

/-! # Reading the three single-root conditions from the actual merged table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy HostFrozenLine
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def tableSample {c n host} (E : HostPopulation.Construction c n host) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (T : List (Selector (R n))) (Y : Finset (Table n host p p U ∅)) :=
  ∑o∈HostTransfer.atoms E,E.population.mass o*(if physicalTable E p p U ∅ o∈Y then
      eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) (HostTransfer.modelData E).model.heavy (freeKept (HostTransfer.modelData E).model n p b) (T.map MergedRootLines.Selector.test)) else 0)

private theorem fixed_seed {c n host} (E : HostPopulation.Construction c n host) (p : Site) (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs)
    (v : RootCondition) (sup : v.support n b) (T : List (Selector (R n))) (j : E.population.Ω) :
    let S:=HostTransfer.first E j;let Q:=HostTransfer.second E j;let m:=(HostTransfer.modelData E).model
    eval S Q (fixedOrder (grid n) m.heavy (singleBase m n p b v false) (T.map MergedRootLines.Selector.test))=
      (if v.event b S Q then eval S Q (fixedOrder (grid n) m.heavy (freeKept m n p b) (T.map MergedRootLines.Selector.test)) else 0):=by
  intro S Q m
  have h:=HostTransfer.physical_history E m rfl j
  rw [eval_fixed _ _ _ _ h.first h.second h.axes,eval_fixed _ _ _ _ h.first h.second h.axes]
  simp only [singleBase,selectedFree,Bool.false_eq_true,ite_false,eval_times,seed_eval h b hb v sup]
  dsimp only [S,Q] at *
  by_cases yes : v.event b (HostTransfer.first E j) (HostTransfer.second E j) <;> simp [yes]

theorem free_sample {c n host} (E : HostPopulation.Construction c n host) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (hb : b∈(HostTransfer.modelData E).model.dirs) (T : List (Selector (R n))) :
    fixedMean E (singleBase (HostTransfer.modelData E).model n p b .free false) T=tableSample E p U b T Finset.univ:=by
  unfold fixedMean tableSample;dsimp only
  apply Finset.sum_congr rfl;intro j _
  rw [fixed_seed E p b hb .free trivial T j]
  simp [RootCondition.event]

theorem record_sample {c n host} (E : HostPopulation.Construction c n host) (p base : Site) (U : Finset (Index (R n)))
    (i : Index (R n)) (keyIn : key p i∈merged p p U ∅) (on : aligned (direction (R n) i) base p=true)
    (v : Option (carrier n host p p U (key p i))×Option (carrier n host p p U (key p i)))
    (F : LineRecords.Record Site) (eqF : siteRecord v=F)
    (sup : supportedRecord ((grid n).filter fun u=>aligned (direction (R n) i) base u=true) F)
    (T : List (Selector (R n))) :
    let b:=direction (R n) i;let k : Slots p p U ∅:=⟨key p i,keyIn⟩
    fixedMean E (singleBase (HostTransfer.modelData E).model n p b (.record base F) false) T=
      tableSample E p U b T (Finset.univ.filter (fun G=>G k=v)):=by
  intro b k
  have same : aligned b base=aligned b p:=by
    funext u;apply Bool.eq_iff_iff.mpr
    rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr on]
  unfold fixedMean tableSample;dsimp only
  apply Finset.sum_congr rfl;intro j _
  have event : RootCondition.event (.record base F) b (HostTransfer.first E j) (HostTransfer.second E j) ↔
      physicalTable E p p U ∅ j k=v:=by
    change actualRecord b base _ _=F ↔ _
    rw [show actualRecord b base (HostTransfer.first E j) (HostTransfer.second E j)=
       actualRecord b p (HostTransfer.first E j) (HostTransfer.second E j) by simp only [actualRecord,same],
       ←observed_table_record E p p p U ∅ i keyIn j,←eqF]
    exact site_record_injective.eq_iff
  rw [fixed_seed E p b (List.get_mem ..) (.record base F) sup T j]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,event]

theorem old_sample {c n host} (E : HostPopulation.Construction c n host) (p u : Site) (U : Finset (Index (R n)))
    (i : Index (R n)) (keyIn : key p i∈merged p p U ∅) (ug : u∈grid n) (uh : point u∈host)
    (on : aligned (direction (R n) i) p u=true) (T : List (Selector (R n))) :
    let b:=direction (R n) i;let k : Slots p p U ∅:=⟨key p i,keyIn⟩
    let z:=markAt p p p U ∅ i keyIn u ug uh on
    fixedMean E (singleBase (HostTransfer.modelData E).model n p b (.old u) false) T=
      ∑tag : Bool,tableSample E p U b T (Finset.univ.filter (fun G=>hasLabel tag (G k) z)):=by
  intro b k z
  unfold fixedMean tableSample;dsimp only
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  let F:=physicalTable E p p U ∅ j
  have old : hasLabel false (F k) z ↔ u∈HostTransfer.first E j:=by simpa only [Bool.false_eq_true,ite_false] using compulsory_label E p p p U ∅ i keyIn u ug uh on false j
  have new : hasLabel true (F k) z ↔ u∈HostTransfer.second E j:=by simpa only [ite_true] using compulsory_label E p p p U ∅ i keyIn u ug uh on true j
  have dis : u∈HostTransfer.first E j→u∉HostTransfer.second E j:=by
    intro a h
    obtain ⟨v,hv,eq⟩:=List.mem_map.mp a
    obtain ⟨w,hw,pw⟩:=List.mem_map.mp h
    have both : v=w:=congrArg point (eq.trans pw.symm)
    have good:=HostPopulation.joint_support E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support j
    exact Finset.disjoint_left.mp good.1.1 (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr (both ▸hw))
  rw [fixed_seed E p b (List.get_mem ..) (.old u) trivial T j,Fintype.sum_bool]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  dsimp only [F] at old new
  simp only [RootCondition.event,List.mem_append,old,new]
  by_cases h : u∈HostTransfer.first E j
  · have no:=dis h
    simp [h,no]
  · by_cases t : u∈HostTransfer.second E j <;> simp [h,t]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
