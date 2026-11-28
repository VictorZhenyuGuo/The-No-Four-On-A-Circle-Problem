import NoFourOnACircleV3_2_PaperReferenceBranches

/-! # Ordinary factors on arbitrary inventories, including a common retained line -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem raw_selected_product {c n} (E : Construction c n) (p q : Site) (U V : Finset (Index (R n)))
    (b : Direction) (T : List (Selector (R n))) (nd : (T.map ticket).Nodup)
    (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (orientation : ∀s∈T,pivot p q U (key s.root s.i)=s.root)
    (covered : ∀s∈T,key s.root s.i∈merged p q U V) :
    (∏k : Slots p q U V,selectedMass E (pivot p q U k.val) b T k.val.1)=positiveProduct E T :=by
  let M:=merged p q U V;let S:=(T.map ticket).toFinset
  let val (k : Key (R n)×Bool):=referenceSlot E ⟨pivot p q U k.1,direction (R n) k.1.1,k.2⟩
  have all : S⊆M×ˢ(Finset.univ : Finset Bool):=by
    intro k hk;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hk);exact Finset.mem_product.mpr ⟨covered s hs,Finset.mem_univ _⟩
  have cv : positiveProduct E T=∏k∈S,val k:=by
    rw [List.prod_toFinset val nd,List.map_map];unfold positiveProduct
    congr 1;apply List.map_congr_left;intro s hs
    change referenceSlot E ⟨s.root,direction (R n) s.i,s.label⟩=referenceSlot E ⟨pivot p q U (key s.root s.i),direction (R n) s.i,s.label⟩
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

def keptAt {c n} (E : Construction c n) (p : Site) (policy : Policy) (b : Direction) (i : Index (R n)) :=
  if keepForced b (direction (R n) i) then policyFactor (model E) p policy (direction (R n) i) else 1

theorem norm_kept_product {c n} (E : Construction c n) (p : Site) (policy : Policy) (b : Direction)
    (U : Finset (Index (R n))) (all : ∀i∈indexes (R n) (keepForced b),i∈U) :
    (2*(model E).G p)⁻¹*(∏i∈U,keptAt E p policy b i)=retainedReference (model E) p policy b :=by
  let D:=indexes (R n) (keepForced b);let f (i : Index (R n)):=policyFactor (model E) p policy (direction (R n) i)
  have eq : U.filter (fun i=>keepForced b (direction (R n) i)=true)=D.toFinset:=by
    ext i;simp only [Finset.mem_filter,List.mem_toFinset,D,indexes,List.mem_filter,List.mem_finRange,true_and,Function.comp_apply]
    exact and_iff_right_of_imp (fun h=>all i (index_mem i _ h))
  have nd : D.Nodup:=(List.nodup_finRange _).filter _
  have nib (xs : List ℚ) : Nibble.product xs=xs.prod:=by induction xs with | nil=>rfl| cons x xs ih=>simp [Nibble.product,ih]
  unfold keptAt;rw [←Finset.prod_filter,eq,List.prod_toFinset f nd]
  unfold retainedReference filteredReference;rw [nib,show (model E).dirs=inventory (R n) from rfl]
  rw [←index_directions,List.map_map];change (2*(model E).G p)⁻¹*(D.map f).prod=(D.map f).prod/(2*(model E).G p);ring

theorem frozen_selected_geometry {r} (p q : Site) (ne : p≠q) (b : Index r) (along : aligned (direction r b) p q=true)
    (U V : Finset (Index r)) (T : List (Selector r))
    (members : ∀s∈T,(s.root=p ∧s.i∈U) ∨(s.root=q ∧s.i∈V))
    (ord : ∀s∈T,keepForced (direction r b) (direction r s.i)=false) :
    (∀s∈T,pivot p q U (key s.root s.i)=s.root) ∧ (∀s∈T,key s.root s.i∈merged p q U V) :=by
  constructor
  · intro s hs;rcases members s hs with ⟨r,di⟩|⟨r,_⟩
    · rw [r];exact if_pos (Finset.mem_image_of_mem (key p) di)
    · rw [r,pivot,if_neg];intro hit
      have head:=((member p U _).mp hit).2
      have same:=along_unique ne ((intercept_iff ..).mp (congrArg Prod.snd head)) along
      have bad:=ord s hs;change s.i=b at same;rw [same] at bad;simp [keepForced] at bad
  · intro s hs;rcases members s hs with ⟨r,di⟩|⟨r,di⟩
    · rw [r];exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ di)
    · rw [r];exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ di)

end
end NoFourCircle.ThirdLayer.MergedRootLines
