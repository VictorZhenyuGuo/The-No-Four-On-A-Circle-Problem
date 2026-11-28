import NoFourOnACircleV3_3_HostPaperReferenceBranches
import NoFourOnACircleV3_3_HostIndependentLeafGates

/-! # Pointwise evaluation of ordinary tests on the independent table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def hitValue {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (s : Selector r) :=
  ((selectedAxes F s).map m.occupancy).sum

def ticketValue {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (z : Key r×Bool) :=
  hitValue m F ⟨pivot p q U z.1,z.1.1,z.2⟩

def chosenValue {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (T : List (Selector r)) (k : Key r) :=
  ∏tag : Bool,if (k,tag)∈(T.map ticket).toFinset then ticketValue m F (k,tag) else 1

theorem read_chosen {r n host e f U V} (m : Model) (F : @Table r n host e.1 f.1 U V)
    (reg : ¬Exceptional (inventory r).toFinset e f) (T : List (Selector r)) (nd : (T.map ticket).Nodup)
    (members : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    (∏k : Slots e.1 f.1 U V,chosenValue m F T k.val)=(T.map (hitValue m F)).prod :=by
  let S:=(T.map ticket).toFinset
  let M:=merged e.1 f.1 U V
  have pivotOk (s) (hs : s∈T) : pivot e.1 f.1 U (key s.root s.i)=s.root :=by
    rcases members s hs with ⟨eq,mem⟩|⟨eq,mem⟩
    · rw [eq];exact first_pivot e.1 f.1 U V ⟨_,mem⟩
    · rw [eq];exact second_pivot reg U V ⟨_,mem⟩
  have all : S⊆M×ˢ(Finset.univ : Finset Bool) :=by
    intro z hz;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hz)
    apply Finset.mem_product.mpr;refine ⟨?_,Finset.mem_univ _⟩
    rcases members s hs with ⟨eq,mem⟩|⟨eq,mem⟩
    · change key s.root s.i∈M;rw [eq];exact (firstSlot e.1 f.1 U V ⟨_,mem⟩).prop
    · change key s.root s.i∈M;rw [eq];exact (secondSlot e.1 f.1 U V ⟨_,mem⟩).prop
  have right : (T.map (hitValue m F)).prod=∏z∈S,ticketValue m F z :=by
    rw [List.prod_toFinset (ticketValue m F) nd,List.map_map];congr 1
    apply List.map_congr_left;intro s hs
    change hitValue m F s=hitValue m F ⟨pivot e.1 f.1 U (key s.root s.i),s.i,s.label⟩
    rw [pivotOk s hs]
  rw [right,Finset.prod_coe_sort M (chosenValue m F T)]
  change (∏k∈M,∏tag : Bool,if (k,tag)∈S then ticketValue m F (k,tag) else 1)=_
  rw [←Finset.prod_product',←Finset.prod_filter]
  congr 1;ext z;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h=>all h)

private theorem read_hit {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (k : Slots p q U V) (tag : Bool) :
    ticketValue m F (k.val,tag)=markHit m (direction r k.val.1) (pivot p q U k.val)
      (if tag then (F k).2 else (F k).1) :=by
  let v:=pivot p q U k.val
  have keyEq:=canonical_key p q U V k.val k.prop
  have read : readLine F v k.val.1=siteRecord (F k):=by
    unfold readLine;dsimp only [v];rw [keyEq,dif_pos k.prop]
  unfold ticketValue hitValue selectedAxes
  dsimp only
  rw [read]
  cases h1:(F k).1 <;> cases h2:(F k).2 <;> cases tag <;>
    simp [siteRecord,h1,h2,unpackRecord,markHit,apply_ite] <;> split <;> simp_all

theorem kept_chosen {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (b : Direction)
    (T : List (Selector r)) (ord : ∀s∈T,keepForced b (direction r s.i)=false) (k : Key r)
    (keep : keepForced b (direction r k.1)=true) : chosenValue m F T k=1 :=by
  have none (tag) : (k,tag)∉(T.map ticket).toFinset:=by
    intro h;obtain ⟨s,hs,e⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    have same : s.i=k.1:=congrArg (fun z : Key r×Bool=>z.1.1) e
    have no:=ord s hs;rw [same,keep] at no;contradiction
  simp [chosenValue,none]

theorem ordinary_chosen {r n host p q U V} (m : Model) (F : @Table r n host p q U V)
    (T : List (Selector r)) (k : Slots p q U V) :
    trialPay m (direction r k.val.1) (pivot p q U k.val)
      (.positives (testLabel T k.val false) (testLabel T k.val true)) (F k)=chosenValue m F T k.val:=by
  simp only [trialPay,chosenValue,Fintype.prod_bool,test_mem,read_hit,ite_false,ite_true,Bool.false_eq_true]
  ring

/-- For one fully specified labelled table the two retained responses and all
ordinary signed tests pay the obligatory reflection vacancy exactly once. -/
theorem full_regular_leaf {c n host p q U V e f} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host p q U V e)
    (t : Forced n host p q U V f) (F : Table n host p q U V) (x y : Bool)
    (hx : tagged h.partner F x) (hy : tagged t.partner F y) (ne : e.2≠e.1) (nf : f.2≠f.1)
    (same : ProbeGraph.axisOf f.1 f.2=ProbeGraph.axisOf e.1 e.2)
    (D J : List (Index (R n))) (hi : h.i∈D) (tj : t.i∈J) (T : List (Selector (R n))) :
    let a:=ProbeGraph.axisOf e.1 e.2
    let P:=policyAxes F e.1 D (compulsory h.i x)
    let Q:=policyAxes F f.1 J (compulsory t.i y)
    let A:=tableAxes F e.1 D++tableAxes F f.1 J
    (P++Q).Nodup → a∉P++Q → regularTestAxes F A T →
    lineResponse (HostTransfer.modelData E).model F e.1 D*lineResponse (HostTransfer.modelData E).model F f.1 J*signedLeaves F (modelVacancies E) T A=
    (1-(HostTransfer.modelData E).model.occupancy a)*policyProduct (HostTransfer.modelData E).model F e.1 D (compulsory h.i x)*
      policyProduct (HostTransfer.modelData E).model F f.1 J (compulsory t.i y)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod :=by
  intro a P Q A nd fresh reg
  have each (s : Selector (R n)) : 1-modelVacancies E (selectedAxes F s).toFinset=hitValue (HostTransfer.modelData E).model F s:=regular_leaf_slot E F s
  rw [regular_leaf_value E F T A reg,←mul_assoc,single_shared_factor E h t F x y hx hy ne nf same D J hi tj nd fresh]
  simp_rw [each]
  rfl

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
