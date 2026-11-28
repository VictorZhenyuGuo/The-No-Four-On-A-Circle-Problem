import NoFourOnACircleV3_3_HostOtherTableWeights
import NoFourOnACircleV3_3_HostUnforcedRead
import NoFourOnACircleV3_3_HostSingleSampleIntegral
import NoFourOnACircleV3_3_HostFrozenCleanReads
import NoFourOnACircleV3_3_HostOneRootInventory

/-! # Physical single-root tables compared with pointwise independent policy products -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

def rawSingle {c n host p U} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U ∅)
    (b : Direction) (T : List (Selector (R n))) :=
  let m:=(HostTransfer.modelData E).model;let D:=indexes (R n) (keepForced b)
  (2*m.G p)⁻¹*(policyProduct m F p D (fun _=>none)*(T.map (hitValue m F)).prod)

theorem single_table_entries {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (window : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (dim0 : 68+4*truncationOrder n≤R n) (p : Site) (pg : p∈grid n) (ph : point p∈host) (i : Index (R n))
    (T : List (Selector (R n))) (ord : T.length≤truncationOrder n)
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length))) :
    let b:=direction (R n) i;let keep:=keepForced b;let U:=(sides p keep keep T).1
    ∃pi : key p i∈merged p p U ∅,
    ∀v : Option (carrier n host p p U (key p i))×Option (carrier n host p p U (key p i)),
    (∀x∈points v.1,x∉points v.2) → (∀x∈points v.1++points v.2,p≠loc x) →
    ∀Y : Finset (Table n host p p U ∅),(∀F∈Y,extendsRecord (frozenTemplate ⟨key p i,pi⟩ v) F) →
    let m:=(HostTransfer.modelData E).model;
    let act:=∑o∈HostTransfer.atoms E,E.population.mass o*(if physicalTable E p p U ∅ o∈Y then
      eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) m.heavy (freeKept m n p b) (T.map MergedRootLines.Selector.test)) else 0)
    MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card*
      ((|act-∑F∈Y,tableLaw E F*rawSingle E F b T|:ℚ):ℝ)≤3*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize (siteRecord v):=by
  intro b keep U;let D:=indexes (R n) keep
  have roots (s : Selector (R n)) (hs : s∈T) : s.root=p:=((single_original p b T sub).2 s hs).1
  have left:= (side_keys p p keep keep T (fun s hs=>Or.inl (roots s hs))).1
  obtain ⟨pi,actBound⟩:=single_sample_integral E lw law window dim0 p pg ph i T ord roots
  refine ⟨pi,?_⟩
  intro v dis apart Y extend m act
  let k : Slots p p U ∅:=⟨key p i,pi⟩;let P:=frozenTemplate k v
  let A (F : Table n host p p U ∅):=tableAxes F p D
  let w (F : Table n host p p U ∅):=candidateFactor (candidateHook p pg ph i pi) m F*lineResponse m F p D
  let middle:=∑F∈Y,w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))
  let S:=MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card
  let delta:=(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize (siteRecord v)
  have clean:=clean_frozen_template k rfl (by simp [aligned]) v dis (fun x hx=>⟨apart x hx,apart x hx⟩)
  have capR : Fintype.card (Slots p p U ∅)≤D.length+T.length:=by
    rw [Fintype.card_coe];simp only [merged,face,Finset.image_empty,Finset.union_empty]
    exact Finset.card_image_le.trans (one_side_slots p keep T roots).2
  have dsz : D.length≤5:=kept_index_count _ _
  have capW (F) (_ : F∈Y) : |w F|≤outerRootCap E.H:=(candidate_response_bound E lw window.first window.second p pg ph i pi b F).trans (one_cap_le E.width)
  have capG (F) (_ : F∈Y) : |rawSingle E F b T|≤outerRootCap E.H:=single_raw_bound E lw window F b p pg ph (fun _=>none) T
  have eq F (_fy : F∈Y) (cl : HostFrozenLine.Local.CleanDemands (demands n host p p U ∅ F)) (_ : ¬charged P F) :
      w F*signedLeaves F (modelVacancies E) T (A F)=rawSingle E F b T:=by
    obtain ⟨u,hu,z,hz,uz⟩:=retained_two E.window.positiveR b
    have no : ¬isOld (candidateHook p pg ph i pi) F:=by
      intro pos;exact clean_candidate F cl p pg u z uz (firstSlot p p U ∅ ⟨u,left _ hu⟩).prop
        (firstSlot p p U ∅ ⟨z,left _ hz⟩).prop (hook_in_positive _ F pos)
    obtain ⟨nd,reg⟩:=single_clean_reads E F cl b T sub
    dsimp only [w,rawSingle,candidateFactor,if_neg no,mul_one]
    rw [mul_assoc,single_no_shared E F D T reg nd,if_neg no,mul_one];rfl
  have formal:=remaining_table_loss E window P clean Y extend A T (by omega) dim0 ord w (fun F=>rawSingle E F b T) capW capG eq
  have s:=prescribed_frozen k v
  change prescribed (demands n host p p U ∅ P)=recordSize (siteRecord v) at s
  dsimp only at formal;rw [s] at formal
  have S0 : 0≤S:=by dsimp [S,MergedRootLines.selectionCount];positivity
  have a : S*((|act-middle|:ℚ):ℝ)≤delta:=actBound v dis apart Y extend
  have f : S*((|middle-∑F∈Y,tableLaw E F*rawSingle E F b T|:ℚ):ℝ)≤2*delta:=by
    apply formal.trans_eq;dsimp only [delta];ring
  exact (weighted_moment_triangle S S0 _ middle _ delta a f).trans_eq (by dsimp only [delta];ring)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
