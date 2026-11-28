import NoFourOnACircleV3_3_HostReferenceRootMean
import NoFourOnACircleV3_2_OriginalSelectors

/-! # Reading each selected ordinary failure mass exactly once -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

export MergedRootLines (ticket oneSelectors member_selector selector_nodup allSelectors original_slots ordinary_subset)

theorem test_mem {r} (T : List (Selector r)) (k : Key r) (tag : Bool) :
    testLabel T k tag=true ↔ (k,tag)∈(T.map ticket).toFinset := by
  simp only [testLabel,List.any_eq_true,decide_eq_true_eq,List.mem_toFinset,List.mem_map,MergedRootLines.ticket,Prod.mk.injEq]

theorem selected_product {c n host} (E : HostPopulation.Construction c n host) {e f : Chord} (reg : ¬Exceptional (inventory (R n)).toFinset e f)
    (U V : Finset (Index (R n))) (b : Direction) (T : List (Selector (R n))) (nd : (T.map ticket).Nodup)
    (members : ∀s∈T,(s.root=e.1 ∧s.i∈U) ∨(s.root=f.1 ∧s.i∈V))
    (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false) :
    (∏i : U,selectedMass E e.1 b T i.val)*(∏j : V,selectedMass E f.1 b T j.val)=(T.map (fun s=>HostThird.referenceSlot (HostTransfer.modelData E) (MergedRootLines.Selector.test s))).prod := by
  let M:=merged e.1 f.1 U V
  let S:=(T.map ticket).toFinset
  let val (k : Key (R n)×Bool):=HostThird.referenceSlot (HostTransfer.modelData E) ⟨pivot e.1 f.1 U k.1,direction (R n) k.1.1,k.2⟩
  have pivotOk (s) (hs : s∈T) : pivot e.1 f.1 U (key s.root s.i)=s.root :=by
    rcases members s hs with ⟨eq,mem⟩|⟨eq,mem⟩
    · rw [eq];exact first_pivot e.1 f.1 U V ⟨_,mem⟩
    · rw [eq];exact second_pivot reg U V ⟨_,mem⟩
  have possible (s) (hs : s∈T) : key s.root s.i∈M := by
    rcases members s hs with ⟨eq,mem⟩|⟨eq,mem⟩
    · rw [eq];exact (firstSlot e.1 f.1 U V ⟨_,mem⟩).prop
    · rw [eq];exact (secondSlot e.1 f.1 U V ⟨_,mem⟩).prop
  have all : S⊆M×ˢ(Finset.univ : Finset Bool) :=by
    intro z hz;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hz);exact Finset.mem_product.mpr ⟨possible s hs,Finset.mem_univ _⟩
  have right : (T.map (fun s=>HostThird.referenceSlot (HostTransfer.modelData E) (MergedRootLines.Selector.test s))).prod=∏z∈S,val z :=by
    rw [List.prod_toFinset val nd,List.map_map]
    congr 1;apply List.map_congr_left;intro s hs
    change HostThird.referenceSlot (HostTransfer.modelData E) ⟨s.root,direction (R n) s.i,s.label⟩=HostThird.referenceSlot (HostTransfer.modelData E) ⟨pivot e.1 f.1 U (key s.root s.i),direction (R n) s.i,s.label⟩
    rw [pivotOk s hs]
  let mono (k : Slots e.1 f.1 U V):=selectedMass E (pivot e.1 f.1 U k.val) b T k.val.1
  have prod:=geometric_product reg U V mono
  have lf (i : U) : mono (firstSlot e.1 f.1 U V i)=selectedMass E e.1 b T i.val:=by unfold mono;rw [first_pivot];rfl
  have rf (j : V) : mono (secondSlot e.1 f.1 U V j)=selectedMass E f.1 b T j.val:=by unfold mono;rw [second_pivot reg];rfl
  simp_rw [lf,rf] at prod
  rw [←prod,right]
  let w (k : Key (R n)):=∏tag : Bool,if (k,tag)∈S then val (k,tag) else 1
  have get (k : Slots e.1 f.1 U V) : mono k=w k.val :=by
    have eq:=canonical_key e.1 f.1 U V k.val k.prop
    unfold mono selectedMass w
    rw [Fintype.prod_bool,eq]
    by_cases keep:keepForced b (direction (R n) k.val.1)=true
    · have none (tag) : (k.val,tag)∉S:=by
        intro h;obtain ⟨s,hs,e⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
        have same : s.i=k.val.1:=congrArg (fun z : Key (R n)×Bool=>z.1.1) e
        have no:=ord s hs;rw [same,keep] at no;contradiction
      simp [keep,none]
    · simp only [if_neg keep,test_mem,val];ring
  simp_rw [get]
  rw [Finset.prod_coe_sort M w]
  change (∏k∈M,∏tag : Bool,if (k,tag)∈S then val (k,tag) else 1)=_
  rw [←Finset.prod_product',←Finset.prod_filter]
  congr 1;ext z;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h=>all h)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
