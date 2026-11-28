import NoFourOnACircleV3_3_HostSingleTableReferences
import NoFourOnACircleV3_3_HostGenericSingleTableLoss
import NoFourOnACircleV3_3_HostSinglePhysicalGate
import NoFourOnACircleV3_3_HostGenericSingleMomentLaw

/-! # Both possible compulsory old marks in the square single-root moment -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem old_entry_law {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k₀ : ℕ) (window : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (dim : 68+4*k₀≤R n) (p u : Site) (pg : p∈grid n) (ph : point p∈host) (ug : u∈grid n) (uh : point u∈host) (ne : u≠p) (i : Index (R n))
    (alignedPair : aligned (direction (R n) i) p u=true) : SingleEntryLaw E k₀ p (direction (R n) i) (.old u) 6:=by
  intro T sub ord
  let b:=direction (R n) i;let keep:=keepForced b;let U:=(sides p keep keep T).1;let m:=(HostTransfer.modelData E).model
  have roots s (hs : s∈T) : s.root=p:=((single_original p b T sub).2 s hs).1
  have left:=(side_keys p p keep keep T (fun s hs=>Or.inl (roots s hs))).1
  have cols:=(one_side_slots p keep T roots).1
  obtain ⟨pi,comp⟩:=single_table_entries E law k₀ window lw dim p pg ph i T ord sub
  let k : Slots p p U ∅:=⟨key p i,pi⟩
  let z:=markAt p p p U ∅ i pi u ug uh alignedPair
  let Y (tag : Bool):=Finset.univ.filter (fun G : Table n host p p U ∅=>hasLabel tag (G k) z)
  let reference (tag : Bool):=(1-m.occupancy (ProbeGraph.axisOf p u))*(((if tag then E.β else E.α)/(n:ℚ))*
    retainedReference m p (.partner b tag u) b*positiveProduct E T)
  let S:=MergedRootLines.selectionCount (k₀) (SecondGeometry.directions (R n)).card;let delta:=sourceError n E.H k₀/(n:ℝ)
  have incl : i∈U:=left _ (index_mem i keep (by simp [keep,b,keepForced]))
  have all (tag : Bool) : S*((|tableSample E p U b T (Y tag)-reference tag|:ℚ):ℝ)≤3*delta:=by
    let v:=chosenLabel tag z
    have dis : ∀x∈points v.1,x∉points v.2:=by cases tag <;> simp [v,chosenLabel,points]
    have away : ∀x∈points v.1++points v.2,p≠loc x:=by cases tag <;> simpa [v,chosenLabel,points,z,markAt] using ne.symm
    have extend (G : Table n host p p U ∅) (mem : G∈Y tag) : extendsRecord (frozenTemplate k v) G:=by
      have hit:=(Finset.mem_filter.mp mem).2
      intro j;by_cases atK:j=k
      · subst j;rw [frozenTemplate,Function.update_self];cases tag <;> simpa [v,chosenLabel,hasLabel,retainsOption] using hit
      · simp [frozenTemplate,atK,retainsOption]
    have bound:=comp v dis away (Y tag) extend
    change S*((|tableSample E p U b T (Y tag)-(∑G∈Y tag,tableLaw E G*rawSingle E G b T)|:ℚ):ℝ)≤_ at bound
    have ref:=pure_old_reference E p ((HostThird.mem_sites _ _).mpr ⟨grid_point pg,ph⟩) U i incl pi z ne tag T sub left cols
    change (∑G∈Y tag,tableLaw E G*rawSingle E G b T)=reference tag at ref
    rw [ref] at bound
    have sz : recordSize (siteRecord v)=1:=by cases tag <;> rfl
    rw [sz,pow_one] at bound
    exact bound.trans_eq (by dsimp only [delta];ring)
  have S0 : 0≤S:=by dsimp [S,MergedRootLines.selectionCount];positivity
  have evt:=old_sample E p u U i pi ug uh alignedPair T
  have ref : singleRetained E p b (.old u)*positiveProduct E T=∑tag : Bool,reference tag:=by
    rw [Fintype.sum_bool];dsimp [HostMergedRootLines.singleRetained,conditionLift,reference];ring
  rw [evt,ref,←Finset.sum_sub_distrib]
  have one:=(Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs (fun tag : Bool=>tableSample E p U b T (Y tag)-reference tag) Finset.univ)
  have triangle:=mul_le_mul_of_nonneg_left one S0
  rw [Rat.cast_sum,Finset.mul_sum] at triangle
  apply (triangle.trans (Finset.sum_le_sum (fun tag _=>all tag))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,RootCondition.size,pow_one]
  dsimp only [delta];ring

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
