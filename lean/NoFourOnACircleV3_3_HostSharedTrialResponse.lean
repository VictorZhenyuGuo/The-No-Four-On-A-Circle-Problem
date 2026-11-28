import NoFourOnACircleV3_2_IndependentLeafGates
import NoFourOnACircleV3_3_HostTablePartnerMass
import NoFourOnACircleV3_3_HostForcedRootTable
import NoFourOnACircleV3_3_HostMergedTableLaw

/-! # Paying for the unique common vacancy in the formal two-root response -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (taggedOccurrence trialAxes response_factors unforced_axes)

def hasSite (tag : Bool) (r : LineRecords.Record Site) (u : Site) :=
  (if tag then (unpackRecord r).2 else (unpackRecord r).1)=some u

theorem tag_read {r n host p q U V} (h : @Hook r n host p q U V) (F : Table n host p q U V) (tag : Bool)
    (hit : tagged h F tag) : hasSite tag (readLine F h.root h.i) h.mark := by
  let e:=F ⟨_,h.member⟩
  let z:=markAt p q h.root U V h.i h.member h.mark h.board h.allowed h.parallel
  change hasLabel tag e z at hit
  rw [readLine,dif_pos h.member]
  change hasSite tag (siteRecord e) h.mark
  cases tag
  · change e.1=some z at hit
    cases oy:e.2 <;> simp [hasSite,siteRecord,hit,oy,unpackRecord,z,markAt] <;> rfl
  · change e.2=some z at hit
    cases ox:e.1 <;> simp [hasSite,siteRecord,hit,ox,unpackRecord,z,markAt] <;> rfl

theorem remove_label_axis (p u : Site) (ne : u≠p) (s : LineRecords.Record Site) (tag : Bool) (hit : hasSite tag s u) :
    (axisList p s).toFinset=insert (ProbeGraph.axisOf p u) (trialAxes p s (some tag)).toFinset := by
  cases s with
  | empty=>cases tag <;> simp [hasSite,unpackRecord] at hit
  | first x=>cases tag <;> simp [hasSite,unpackRecord] at hit;subst x;simp [trialAxes,taggedOccurrence,axisList,unpackRecord,ne]
  | second y=>cases tag <;> simp [hasSite,unpackRecord] at hit;subst y;simp [trialAxes,taggedOccurrence,axisList,unpackRecord,ne]
  | both x y=>
    cases tag <;> simp [hasSite,unpackRecord] at hit
    · subst x;by_cases eq:y=p <;> simp [trialAxes,taggedOccurrence,axisList,unpackRecord,ne,eq]
    · subst y;by_cases eq:x=p <;> simp [trialAxes,taggedOccurrence,axisList,unpackRecord,ne,eq];exact Finset.pair_comm ..

def policyAxes {r n host p q U V} (F : @Table r n host p q U V) (root : Site) (D : List (Index r)) (term : Index r→Option Bool) :=
  D.flatMap (fun j=>trialAxes root (readLine F root j) (term j))

def policyProduct {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (root : Site) (D : List (Index r)) (term : Index r→Option Bool) :=
  Nibble.product (D.map (fun i=>m.response (direction r i) root (readLine F root i) true (term i)))

theorem policy_product {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) (term : Index r→Option Bool) :
    policyProduct m F x D term=lineResponse m F x D*((policyAxes F x D term).map (fun a=>1-m.occupancy a)).prod := by
  induction D with
  | nil=>simp [policyProduct,lineResponse,policyAxes,Nibble.product]
  | cons s T ih=>
    change (m.response _ _ _ true _)*policyProduct m F x T term=(m.response _ _ _ false none*lineResponse m F x T)*_
    rw [response_factors,ih]
    simp only [policyAxes,List.flatMap_cons,List.map_append,List.prod_append]
    ring

def compulsory {r} (i : Index r) (tag : Bool) (j : Index r) : Option Bool := if j=i then some tag else none

theorem forced_set {r n host p q U V e} (h : @Forced r n host p q U V e) (F : Table n host p q U V) (tag : Bool)
    (hit : tagged h.partner F tag) (ne : e.2≠e.1) (D : List (Index r)) (own : h.i∈D) :
    (tableAxes F e.1 D).toFinset=insert (ProbeGraph.axisOf e.1 e.2) (policyAxes F e.1 D (compulsory h.i tag)).toFinset := by
  let a:=ProbeGraph.axisOf e.1 e.2
  have pinned:=remove_label_axis e.1 e.2 ne (readLine F e.1 h.i) tag (tag_read h.partner F tag hit)
  have mem (b) : b∈axisList e.1 (readLine F e.1 h.i) ↔ b=a ∨ b∈trialAxes e.1 (readLine F e.1 h.i) (some tag) := by
    rw [←List.mem_toFinset,pinned,Finset.mem_insert,List.mem_toFinset]
  ext b
  simp only [tableAxes,policyAxes,List.mem_toFinset,List.mem_flatMap,Finset.mem_insert]
  constructor
  · rintro ⟨j,hj,hb⟩
    by_cases x:j=h.i
    · subst j;rcases (mem b).mp hb with eq|hb
      · exact Or.inl eq
      · exact Or.inr ⟨_,own,by simpa [compulsory] using hb⟩
    · exact Or.inr ⟨j,hj,by simpa [compulsory,x,unforced_axes] using hb⟩
  · rintro (eq|⟨j,hj,hb⟩)
    · exact ⟨h.i,own,(mem b).mpr (Or.inl eq)⟩
    · by_cases x:j=h.i
      · subst j;exact ⟨_,own,(mem b).mpr (Or.inr (by simpa [compulsory] using hb))⟩
      · exact ⟨j,hj,by simpa [compulsory,x,unforced_axes] using hb⟩

/-- Both original positive tags may be chosen arbitrarily. On any table
with no further coincident retained queries the exact formal product has
one common factor, as in the manuscript's two-root moment. -/
theorem single_shared_factor {c n host p q U V e f} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host p q U V e) (t : Forced n host p q U V f)
    (F : Table n host p q U V) (x y : Bool) (hx : tagged h.partner F x) (hy : tagged t.partner F y)
    (ne : e.2≠e.1) (nf : f.2≠f.1) (same : ProbeGraph.axisOf f.1 f.2=ProbeGraph.axisOf e.1 e.2)
    (D J : List (Index (R n))) (hi : h.i∈D) (tj : t.i∈J) :
    let a:=ProbeGraph.axisOf e.1 e.2
    let P:=policyAxes F e.1 D (compulsory h.i x)
    let Q:=policyAxes F f.1 J (compulsory t.i y)
    (P++Q).Nodup → a∉P++Q →
    lineResponse (HostTransfer.modelData E).model F e.1 D*lineResponse (HostTransfer.modelData E).model F f.1 J*
      modelVacancies E (tableAxes F e.1 D++tableAxes F f.1 J).toFinset=
    (1-(HostTransfer.modelData E).model.occupancy a)*policyProduct (HostTransfer.modelData E).model F e.1 D (compulsory h.i x)*policyProduct (HostTransfer.modelData E).model F f.1 J (compulsory t.i y) := by
  intro a P Q nd separate
  have eq : (tableAxes F e.1 D++tableAxes F f.1 J).toFinset=insert a (P++Q).toFinset :=by
    rw [List.toFinset_append,forced_set h F x hx ne D hi,forced_set t F y hy nf J tj,same,List.toFinset_append,Finset.insert_union,Finset.union_insert,Finset.insert_idem]
  rw [eq,modelVacancies,HostFrozenLine.Local.modelVacancies,Finset.prod_insert (by simpa using separate),List.prod_toFinset _ nd,policy_product,policy_product]
  simp only [List.map_append,List.prod_append,P,Q,show (HostTransfer.modelData E).model.occupancy=(HostTransfer.modelData E).occupancy from rfl]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
