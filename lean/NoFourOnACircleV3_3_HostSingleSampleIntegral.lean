import NoFourOnACircleV3_3_HostFrozenPairIntegral
import NoFourOnACircleV3_3_HostMergedIntersections

/-! # One physical root at a fixed selection of arbitrary ordinary tests -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option exponentiation.threshold 12000

theorem one_side_slots {r} (p : Site) (keep : Direction → Bool) (T : List (Selector r))
    (roots : ∀z∈T,z.root=p) : (∀s∈T,s.i∈(sides p keep keep T).1) ∧
    (sides p keep keep T).1.card≤(indexes r keep).length+T.length := by
  induction T with
  | nil => exact ⟨by simp,List.toFinset_card_le _⟩
  | cons s T ih =>
    obtain ⟨every,cap⟩:=ih (fun z hz=>roots z (List.mem_cons_of_mem _ hz))
    simp only [sides,if_pos (roots s List.mem_cons_self),List.length_cons]
    refine ⟨?_,(Finset.card_insert_le ..).trans (by omega)⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (every z mem)

theorem single_sample_integral {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (law : HostPopulation.PatternLaw E) (window : MomentPaperWindow E)
    (dim0 : 68+4*truncationOrder n≤R n) (p : Site) (pg : p∈grid n) (ph : point p∈host) (i : Index (R n))
    (T : List (Selector (R n))) (ord : T.length≤truncationOrder n) (roots : ∀z∈T,z.root=p) :
    let b:=direction (R n) i;let keep:=keepForced b;let D:=indexes (R n) keep
    let U:=(sides p keep keep T).1;let V:=(∅ : Finset (Index (R n)))
    ∃pi : key p i∈merged p p U V,
    ∀v : Option (carrier n host p p U (key p i))×Option (carrier n host p p U (key p i)),
    (∀x∈points v.1,x∉points v.2) → (∀x∈points v.1++points v.2,p≠loc x) →
    ∀Y : Finset (Table n host p p U V),(∀F∈Y,extendsRecord (frozenTemplate ⟨key p i,pi⟩ v) F) →
    let m:=(HostTransfer.modelData E).model;let A (F : Table n host p p U V):=tableAxes F p D
    let w (F : Table n host p p U V):=candidateFactor (candidateHook p pg ph i pi) m F*lineResponse m F p D
    let ref:=∑F∈Y,w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))
    let actual:=∑o∈HostTransfer.atoms E,E.population.mass o*(if physicalTable E p p U V o∈Y then
      eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) m.heavy (freeKept m n p b) (T.map MergedRootLines.Selector.test)) else 0)
    MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card*((|actual-ref|:ℚ):ℝ)≤
      (realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize (siteRecord v) := by
  intro b keep D U V
  have same s (hs : s∈T) : s.root=p ∨s.root=p:=Or.inl (roots s hs)
  obtain ⟨left,_,_⟩:=side_keys p p keep keep T same
  have l j (mem : j∈U) : key p j∈merged p p U V:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)
  obtain ⟨allOn,cardU⟩:=one_side_slots p keep T roots
  have covered s (hs : s∈T) : key s.root s.i∈merged p p U V:=(roots s hs).symm ▸ l _ (allOn s hs)
  have own : i∈D:=index_mem i keep (by simp [b,keep,keepForced])
  let pi:=l i (left i own)
  refine ⟨pi,?_⟩
  intro v dis outside Y extend m A w ref actual
  let k : Slots p p U V:=⟨key p i,pi⟩
  let P:=frozenTemplate k v
  have clean:=clean_frozen_template k rfl (by simp [aligned]) v dis (fun x hx=>⟨outside x hx,outside x hx⟩)
  have normal : prescribed (demands n host p p U V P)=recordSize (siteRecord v):=prescribed_frozen .. 
  have capR : Fintype.card (Slots p p U V)≤D.length+T.length:=by
    rw [Fintype.card_coe];simp only [V,merged,face,Finset.image_empty,Finset.union_empty]
    exact Finset.card_image_le.trans cardU
  have Ds : D.length≤5:=kept_index_count _ _
  have ct (F : Table n host p p U V) : (A F).length≤20:=by
    have h:=paper_axis_rank (p,p) (p,p) b b F
    change (A F++A F).length≤20 at h;rw [List.length_append] at h;omega
  have K (F) (_ : F∈Y) : |w F|≤outerRootCap E.H:=by
    have h:=candidate_response_bound E lw window.first window.second p pg ph i pi b F
    have one : (1:ℚ)≤(2:ℚ)^512*(9*E.H)^5:=one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [E.width]))
    apply h.trans ((le_mul_of_one_le_right (zero_le_one.trans one) one).trans_eq _)
    unfold outerRootCap;ring
  have good (F : Table n host p p U V) : goodLeaves F T (A F):=by
    intro cl C hc
    obtain ⟨j,hj,j',hj',ne⟩:=retained_two E.window.positiveR b
    exact single_root_free F cl (clean_candidate F cl p pg j j' ne (l _ (left _ hj)) (l _ (left _ hj'))) C
      (leaf_queries F T same _ (based_query F p (Or.inl rfl) D) C hc)
  have gate:=paper_charged_outer_at E law window dim0 P clean Y extend A T ord
    (fun s hs=>(roots s hs).symm ▸pg) covered i (fun F _=>base_physical E F p pg D)
    (20+T.length) (fun F _=>Nat.add_le_add_right (ct F) _) (by omega)
    (fun F _ bad=>(bad (good F)).elim) w K
  let vW (F : Table n host p p U V):=if F∈Y then w F else 0
  have integral:=gated_tests_integral E m rfl p p U V T covered vW A
  have phys : actual = ∑F∈Y,w F*signedLeaves F (recordVacancy E (demands n host p p U V F)) T (A F):=by
    have restricted : (∑F,vW F*signedLeaves F (recordVacancy E (demands n host p p U V F)) T (A F))=∑F∈Y,w F*signedLeaves F (recordVacancy E (demands n host p p U V F)) T (A F):=by
      simp_rw [vW,ite_mul,zero_mul];rw [←Finset.sum_filter];simp
    rw [←restricted,←integral]
    apply Finset.sum_congr rfl;intro o _
    have hist:=HostTransfer.physical_history E m rfl o
    have ff:=free_kept_table E p pg ph i pi b (fun j hj=>l j (left j hj)) o
    change eval (HostTransfer.first E o) (HostTransfer.second E o) (freeKept m n p b)=w (physicalTable E p p U V o)*_ at ff
    by_cases hit:physicalTable E p p U V o∈Y
    · simp only [if_pos hit,vW,eval_fixed _ _ _ _ hist.first hist.second hist.axes,ff,List.map_map,Function.comp_def]
      dsimp only [A];ring
    · simp [vW,hit]
  change MergedRootLines.selectionCount _ _*((|∑F∈Y,w F*(_-_)|:ℚ):ℝ)≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^prescribed (demands n host p p U V P) at gate
  rw [normal] at gate
  rw [phys];dsimp only [ref]
  rw [←Finset.sum_sub_distrib];simp only [←mul_sub];exact gate

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
