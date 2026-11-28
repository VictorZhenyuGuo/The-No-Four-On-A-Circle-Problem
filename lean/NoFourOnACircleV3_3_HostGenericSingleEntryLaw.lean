import NoFourOnACircleV3_3_HostSingleTableReferences
import NoFourOnACircleV3_3_HostGenericSingleTableLoss
import NoFourOnACircleV3_3_HostSinglePhysicalGate
import NoFourOnACircleV3_3_HostGenericSingleMomentLaw
import NoFourOnACircleV3_3_HostPaperRecordEncoding

/-! # The original one-root fixed-order estimates for free and fully frozen line records -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1100000

theorem free_entry_law {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k₀ : ℕ) (window : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (dim : 68+4*k₀≤R n) (p : Site) (pg : p∈grid n) (ph : point p∈host) (i : Index (R n)) :
    SingleEntryLaw E k₀ p (direction (R n) i) .free 3:=by
  intro T sub ord
  let b:=direction (R n) i;let keep:=keepForced b;let U:=(sides p keep keep T).1;let m:=(HostTransfer.modelData E).model
  have roots s (hs : s∈T) : s.root=p:=((single_original p b T sub).2 s hs).1
  have left:=(side_keys p p keep keep T (fun s hs=>Or.inl (roots s hs))).1
  have cols:=(one_side_slots p keep T roots).1
  obtain ⟨pi,comp⟩:=single_table_entries E law k₀ window lw dim p pg ph i T ord sub
  let k : Slots p p U ∅:=⟨key p i,pi⟩
  let v : Option (carrier n host p p U k.val)×Option (carrier n host p p U k.val):=(none,none)
  have extend (F : Table n host p p U ∅) : extendsRecord (frozenTemplate k v) F:=by
    intro j;by_cases same:j=k
    · subst j;simp [frozenTemplate,v,retainsOption]
    · simp [frozenTemplate,v,retainsOption,same]
  have bound:=comp v (by simp [v,points]) (by simp [v,points]) Finset.univ (fun F _=>extend F)
  change MergedRootLines.selectionCount _ _*((|tableSample E p U b T Finset.univ-(∑F : Table n host p p U ∅,tableLaw E F*rawSingle E F b T)|:ℚ):ℝ)≤_ at bound
  rw [pure_free_reference E p ((HostThird.mem_sites _ _).mpr ⟨grid_point pg,ph⟩) U b T left sub cols,←free_sample E p U b (List.get_mem ..)] at bound
  exact bound

theorem record_entry_law {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k₀ : ℕ) (window : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (dim : 68+4*k₀≤R n) (base p : Site) (pg : p∈grid n) (ph : point p∈host) (i : Index (R n))
    (on : aligned (direction (R n) i) base p=true) (F : LineRecords.Record Site)
    (valid : distinctRecord F) (support : supportedRecord ((grid n).filter (fun z=>aligned (direction (R n) i) base z=true)) F)
    (allowed : ∀z∈frozenMarks F,point z∈host) (away : p∉frozenMarks F) : SingleEntryLaw E k₀ p (direction (R n) i) (.record base F) 3:=by
  intro T sub ord
  let b:=direction (R n) i;let keep:=keepForced b;let U:=(sides p keep keep T).1
  have roots s (hs : s∈T) : s.root=p:=((single_original p b T sub).2 s hs).1
  have left:=(side_keys p p keep keep T (fun s hs=>Or.inl (roots s hs))).1
  have cols:=(one_side_slots p keep T roots).1
  obtain ⟨pi,comp⟩:=single_table_entries E law k₀ window lw dim p pg ph i T ord sub
  let k : Slots p p U ∅:=⟨key p i,pi⟩
  obtain ⟨v,eq,dis,_⟩:=encode_record i pi base on F support allowed valid
  let Y:=Finset.univ.filter (fun G : Table n host p p U ∅=>G k=v)
  have apart (x : GridPoint) (hx : x∈points v.1++points v.2) : p≠loc x:=by
    intro hit;apply away;rw [hit,←eq];exact (paper_members v x).mp hx
  have bound:=comp v (feasible_marks v dis) apart Y (fun G hg=>extends_frozen k v G (Finset.mem_filter.mp hg).2)
  have incl : i∈U:=left _ (index_mem i keep (by simp [keep,b,keepForced]))
  have ref:=pure_frozen_reference E p ((HostThird.mem_sites _ _).mpr ⟨grid_point pg,ph⟩) U i incl pi v base ((intercept_iff ..).mp ((intercept_iff ..).mpr on).symm) T sub left cols
  change MergedRootLines.selectionCount _ _*((|tableSample E p U b T Y-(∑G∈Y,tableLaw E G*rawSingle E G b T)|:ℚ):ℝ)≤_ at bound
  have id:=record_sample E p base U i pi on v F eq support T
  change _=tableSample E p U b T Y at id
  rw [←id,ref,eq] at bound
  exact bound

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
