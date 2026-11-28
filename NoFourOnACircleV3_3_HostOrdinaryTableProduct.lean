import NoFourOnACircleV3_3_HostPaperReferenceBranches
import NoFourOnACircleV3_2_OrdinaryTableProduct

/-! # Ordinary factors on arbitrary inventories, including a common retained line -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (index_mem)

theorem raw_selected_product {c n host} (E : HostPopulation.Construction c n host) (p q : Site) (U V : Finset (Index (R n)))
    (b : Direction) (T : List (Selector (R n))) (nd : (T.map ticket).Nodup)
    (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (orientation : ∀s∈T,pivot p q U (key s.root s.i)=s.root)
    (covered : ∀s∈T,key s.root s.i∈merged p q U V) :
    (∏k : Slots p q U V,selectedMass E (pivot p q U k.val) b T k.val.1)=positiveProduct E T :=by
  let M:=merged p q U V;let S:=(T.map ticket).toFinset
  let val (k : Key (R n)×Bool):=HostThird.referenceSlot (HostTransfer.modelData E) ⟨pivot p q U k.1,direction (R n) k.1.1,k.2⟩
  have all : S⊆M×ˢ(Finset.univ : Finset Bool):=by
    intro k hk;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hk);exact Finset.mem_product.mpr ⟨covered s hs,Finset.mem_univ _⟩
  have cv : positiveProduct E T=∏k∈S,val k:=by
    rw [List.prod_toFinset val nd,List.map_map];unfold positiveProduct
    congr 1;apply List.map_congr_left;intro s hs
    change HostThird.referenceSlot (HostTransfer.modelData E) ⟨s.root,direction (R n) s.i,s.label⟩=HostThird.referenceSlot (HostTransfer.modelData E) ⟨pivot p q U (key s.root s.i),direction (R n) s.i,s.label⟩
    rw [orientation s hs]
  let w (k : Key (R n)):=∏tag : Bool,if (k,tag)∈S then val (k,tag) else 1
  have one (k : Slots p q U V) : selectedMass E (pivot p q U k.val) b T k.val.1=w k.val :=by
    unfold selectedMass w;rw [Fintype.prod_bool,canonical_key p q U V k.val k.prop]
    by_cases keep:keepForced b (direction (R n) k.val.1)=true
    · have none (tag) : (k.val,tag)∉S:=by
        intro h;obtain ⟨s,hs,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
        have same : s.i=k.val.1:=congrArg (fun z : Key (R n)×Bool=>z.1.1) eq
        have no:=ord s hs;rw [same,keep] at no;contradiction
      simp [keep,none]
    · simp only [if_neg keep,test_mem,val];ring
  simp_rw [one];rw [Finset.prod_coe_sort M w,cv]
  change (∏k∈M,∏tag : Bool,if (k,tag)∈S then val (k,tag) else 1)=_
  rw [←Finset.prod_product',←Finset.prod_filter]
  congr 1;ext z;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h=>all h)

def keptAt {c n host} (E : HostPopulation.Construction c n host) (p : Site) (policy : Policy) (b : Direction) (i : Index (R n)) :=
  if keepForced b (direction (R n) i) then policyFactor (HostTransfer.modelData E).model p policy (direction (R n) i) else 1

theorem norm_kept_product {c n host} (E : HostPopulation.Construction c n host) (p : Site) (policy : Policy) (b : Direction)
    (U : Finset (Index (R n))) (all : ∀i∈indexes (R n) (keepForced b),i∈U) :
    (2*(HostTransfer.modelData E).model.G p)⁻¹*(∏i∈U,keptAt E p policy b i)=retainedReference (HostTransfer.modelData E).model p policy b :=by
  let D:=indexes (R n) (keepForced b);let f (i : Index (R n)):=policyFactor (HostTransfer.modelData E).model p policy (direction (R n) i)
  have eq : U.filter (fun i=>keepForced b (direction (R n) i)=true)=D.toFinset:=by
    ext i;simp only [Finset.mem_filter,List.mem_toFinset,D,indexes,List.mem_filter,List.mem_finRange,true_and,Function.comp_apply]
    exact and_iff_right_of_imp (fun h=>all i (index_mem i _ h))
  have nd : D.Nodup:=(List.nodup_finRange _).filter _
  have nib (xs : List ℚ) : Nibble.product xs=xs.prod:=by induction xs with | nil=>rfl| cons x xs ih=>simp [Nibble.product,ih]
  unfold keptAt;rw [←Finset.prod_filter,eq,List.prod_toFinset f nd]
  unfold retainedReference filteredReference;rw [nib,show (HostTransfer.modelData E).model.dirs=inventory (R n) from rfl]
  rw [←index_directions,List.map_map];change (2*(HostTransfer.modelData E).model.G p)⁻¹*(D.map f).prod=(D.map f).prod/(2*(HostTransfer.modelData E).model.G p);ring

export MergedRootLines (frozen_selected_geometry)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
