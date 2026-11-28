import NoFourOnACircleV3_2_SingleSlices
import NoFourOnACircleV3_2_PaperRecordEncoding

/-! # Reading the three single-root conditions from the actual merged table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy FrozenLine
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def tableSample {c n} (E : Construction c n) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (T : List (Selector (R n))) (Y : Finset (Table n p p U ∅)) :=
  let X:=asExperiment E
  ∑o∈X.atoms,X.law.mass o*(if physicalTable E p p U ∅ o∈Y then
      eval (X.first o) (X.second o) (fixedOrder (grid n) (model E).heavy (freeKept (model E) n p b) (T.map Selector.test)) else 0)

private theorem fixed_seed {c n} (E : Construction c n) (p : Site) (b : Direction) (hb : b∈(model E).dirs)
    (v : RootCondition) (sup : v.support n b) (T : List (Selector (R n))) (j : E.population.Ω) :
    let X:=asExperiment E;let S:=X.first j;let Q:=X.second j;let m:=model E
    eval S Q (fixedOrder (grid n) m.heavy (singleBase m n p b v false) (T.map Selector.test))=
      (if v.event b S Q then eval S Q (fixedOrder (grid n) m.heavy (freeKept m n p b) (T.map Selector.test)) else 0):=by
  intro X S Q m
  have h:=physical_history X m rfl E.support j
  rw [eval_fixed _ _ _ _ h.first h.second h.axes,eval_fixed _ _ _ _ h.first h.second h.axes]
  simp only [singleBase,selectedFree,Bool.false_eq_true,ite_false,eval_times,seed_eval h b hb v sup]
  dsimp only [S,Q] at *
  by_cases yes : v.event b (X.first j) (X.second j) <;> simp [yes]

theorem free_sample {c n} (E : Construction c n) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (hb : b∈(model E).dirs) (T : List (Selector (R n))) :
    fixedMean E (singleBase (model E) n p b .free false) T=tableSample E p U b T Finset.univ:=by
  unfold fixedMean tableSample;dsimp only
  apply Finset.sum_congr rfl;intro j _
  rw [fixed_seed E p b hb .free trivial T j]
  simp [RootCondition.event]

theorem record_sample {c n} (E : Construction c n) (p base : Site) (U : Finset (Index (R n)))
    (i : Index (R n)) (keyIn : key p i∈merged p p U ∅) (on : aligned (direction (R n) i) base p=true)
    (v : Option (carrier n p p U (key p i))×Option (carrier n p p U (key p i)))
    (F : LineRecords.Record Site) (eqF : siteRecord v=F)
    (sup : supportedRecord ((grid n).filter fun u=>aligned (direction (R n) i) base u=true) F)
    (T : List (Selector (R n))) :
    let b:=direction (R n) i;let k : Slots p p U ∅:=⟨key p i,keyIn⟩
    fixedMean E (singleBase (model E) n p b (.record base F) false) T=
      tableSample E p U b T (Finset.univ.filter (fun G=>G k=v)):=by
  intro b k
  have same : aligned b base=aligned b p:=by
    funext u;apply Bool.eq_iff_iff.mpr
    rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr on]
  unfold fixedMean tableSample;dsimp only
  apply Finset.sum_congr rfl;intro j _
  have event : RootCondition.event (.record base F) b ((asExperiment E).first j) ((asExperiment E).second j) ↔
      physicalTable E p p U ∅ j k=v:=by
    change actualRecord b base _ _=F ↔ _
    rw [show actualRecord b base ((asExperiment E).first j) ((asExperiment E).second j)=
       actualRecord b p ((asExperiment E).first j) ((asExperiment E).second j) by simp only [actualRecord,same],
       ←observed_table_record E p p p U ∅ i keyIn j,←eqF]
    exact site_record_injective.eq_iff
  rw [fixed_seed E p b (List.get_mem ..) (.record base F) sup T j]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,event]

theorem old_sample {c n} (E : Construction c n) (p u : Site) (U : Finset (Index (R n)))
    (i : Index (R n)) (keyIn : key p i∈merged p p U ∅) (ug : u∈grid n)
    (on : aligned (direction (R n) i) p u=true) (T : List (Selector (R n))) :
    let b:=direction (R n) i;let k : Slots p p U ∅:=⟨key p i,keyIn⟩
    let z:=markAt p p p U ∅ i keyIn u ug on
    fixedMean E (singleBase (model E) n p b (.old u) false) T=
      ∑tag : Bool,tableSample E p U b T (Finset.univ.filter (fun G=>hasLabel tag (G k) z)):=by
  intro b k z
  unfold fixedMean tableSample;dsimp only
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  let X:=asExperiment E
  let F:=physicalTable E p p U ∅ j
  have old : hasLabel false (F k) z ↔ u∈X.first j:=by simpa only [Bool.false_eq_true,ite_false] using compulsory_label E p p p U ∅ i keyIn u ug on false j
  have new : hasLabel true (F k) z ↔ u∈X.second j:=by simpa only [ite_true] using compulsory_label E p p p U ∅ i keyIn u ug on true j
  have dis : u∈X.first j→u∉X.second j:=by
    intro a h
    obtain ⟨v,hv,eq⟩:=List.mem_map.mp a
    obtain ⟨w,hw,pw⟩:=List.mem_map.mp h
    have both : v=w:=congrArg point (eq.trans pw.symm)
    have good:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support j
    exact Finset.disjoint_left.mp good.1 (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr (both ▸hw))
  rw [fixed_seed E p b (List.get_mem ..) (.old u) trivial T j,Fintype.sum_bool]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  dsimp only [F] at old new
  simp only [RootCondition.event,List.mem_append,old,new]
  dsimp only [X]
  by_cases h : u∈X.first j
  · have no:=dis h
    dsimp only [X] at h no; simp [h,no]
  · by_cases t : u∈X.second j <;> dsimp only [X] at h t <;> simp [h,t]

end
end NoFourCircle.ThirdLayer.MergedRootLines
