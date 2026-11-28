import NoFourOnACircleV3_3_HostRegularTrialReadout

/-! # Equality of the independent trial plan and the geometric readout on regular tables -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

private theorem distinct_keys {r e f} (reg : ¬Exceptional (inventory r).toFinset e f) (i j : Index r) :
    key e.1 i≠key f.1 j :=by
  intro hk;have eidx : i=j:=congrArg Prod.fst hk;subst j
  exact regular_endpoints reg false false i ((intercept_iff ..).mp (congrArg Prod.snd hk))

def slotCompulsory {r n host p q U V e f} (h : @Forced r n host p q U V e) (t : Forced n host p q U V f)
    (x y : Bool) (k : Slots p q U V) : Option Bool :=
  if k=h.slot then some x else if k=t.slot then some y else none

def pivotKept {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (b : Direction)
    (term : Slots p q U V→Option Bool) (k : Slots p q U V) : ℚ :=
  let d:=direction r k.val.1
  let v:=pivot p q U k.val
  if keepForced b d then m.response d v (siteRecord (F k)) true (term k) else 1

private theorem present {r n host p q U V e} (h : @Forced r n host p q U V e) (F : Table n host p q U V) (x : Bool) :
    tagged h.partner F x ↔ (if x then (F h.slot).2 else (F h.slot).1)=some h.value :=by
  cases x <;> rfl

theorem pay_slot {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e)
    (t : @Forced (R n) n host e.1 f.1 U V f) (F : @Table (R n) n host e.1 f.1 U V) (x y : Bool) (T : List (Selector (R n)))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (hx : tagged h.partner F x) (hy : tagged t.partner F y)
    (ord : ∀s∈T,keepForced (direction (R n) h.i) (direction (R n) s.i)=false)
    (k : Slots e.1 f.1 U V) :
    let b:=direction (R n) h.i
    trialPay (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot e.1 f.1 U k.val) (pairPlan h t b T x y k) (F k)=
      pivotKept (HostTransfer.modelData E).model F b (slotCompulsory h t x y) k*chosenValue (HostTransfer.modelData E).model F T k.val:=by
  intro b
  have hitH : keepForced b (direction (R n) h.slot.val.1)=true:=by simp [b,Forced.slot,key,keepForced]
  have hitT : keepForced b (direction (R n) t.slot.val.1)=true:=by simpa only [show t.slot.val.1=t.i from rfl,common] using hitH
  have ht:=distinct_root_forcings h t reg
  by_cases hk:k=h.slot
  · subst k;rw [(forced_roles h t ht b T x y).1,trialPay,if_pos ((present h F x).mp hx)]
    simp [pivotKept,slotCompulsory,hitH,kept_chosen (HostTransfer.modelData E).model F b T ord _ hitH]
  by_cases tk:k=t.slot
  · subst k;rw [(forced_roles h t ht b T x y).2,trialPay,if_pos ((present t F y).mp hy)]
    simp [pivotKept,slotCompulsory,hk,hitT,kept_chosen (HostTransfer.modelData E).model F b T ord _ hitT]
  rw [pairPlan,dif_neg hk,dif_neg tk]
  by_cases keep:keepForced b (direction (R n) k.val.1)=true
  · simp [keep,trialPay,pivotKept,slotCompulsory,hk,tk,kept_chosen (HostTransfer.modelData E).model F b T ord _ keep]
  · rw [if_neg keep,ordinary_chosen];simp [pivotKept,keep]

private theorem as_prod (v : List ℚ) : Nibble.product v=v.prod :=by
  induction v with
  | nil =>rfl
  | cons a v ih=>simp [Nibble.product,ih]

theorem collect_policy {r n host p q U V} (m : Model) (F : @Table r n host p q U V)
    (z : Site) (K : Finset (Index r)) (b : Direction) (term : Index r→Option Bool)
    (incl : ∀i∈indexes r (keepForced b),i∈K) :
    (∏i : K,if keepForced b (direction r i.val) then m.response (direction r i.val) z (readLine F z i.val) true (term i.val) else 1)=
      policyProduct m F z (indexes r (keepForced b)) term :=by
  let D:=indexes r (keepForced b);let resp (i : Index r):=m.response (direction r i) z (readLine F z i) true (term i)
  have same : K.filter (fun i=>keepForced b (direction r i)=true)=D.toFinset:=by
    ext i;simp only [Finset.mem_filter,List.mem_toFinset];have eq : i∈D ↔ keepForced b (direction r i)=true:=by simp [D,indexes]
    rw [←eq];exact and_iff_right_of_imp (incl i)
  let select (i : Index r):=if keepForced b (direction r i) then resp i else 1
  change (∏i : K,select i.val)=_
  rw [Finset.prod_coe_sort K select]
  change (∏i∈K,if keepForced b (direction r i)=true then resp i else 1)=_
  have nd : D.Nodup:=(List.nodup_finRange _).filter _
  rw [←Finset.prod_filter,same,List.prod_toFinset resp nd,policyProduct,as_prod]

theorem table_kept {r n host e f U V} (m : Model) (F : @Table r n host e.1 f.1 U V)
    (h : Forced n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f) (reg : ¬Exceptional (inventory r).toFinset e f)
    (b : Direction) (x y : Bool) (left : ∀i∈indexes r (keepForced b),i∈U) (right : ∀i∈indexes r (keepForced b),i∈V) :
    let D:=indexes r (keepForced b)
    (∏k,pivotKept m F b (slotCompulsory h t x y) k)=policyProduct m F e.1 D (compulsory h.i x)*policyProduct m F f.1 D (compulsory t.i y):=by
  intro D
  rw [geometric_product reg U V]
  apply congrArg₂ (·*·)
  · refine Eq.trans (Finset.prod_congr rfl ?_) (collect_policy m F e.1 U b (compulsory h.i x) left)
    intro i _;let k:=firstSlot e.1 f.1 U V i
    have matchH : k=h.slot ↔ i.val=h.i:=⟨fun eq=>congrArg (fun l : Slots e.1 f.1 U V=>l.val.1) eq,fun eq=>Subtype.ext (congrArg (key e.1) eq)⟩
    have notT : k≠t.slot:=fun eq=>distinct_keys reg i.val t.i (congrArg Subtype.val eq)
    have comp : slotCompulsory h t x y k=compulsory h.i x i.val:=by simp [slotCompulsory,compulsory,matchH,notT]
    change pivotKept m F b (slotCompulsory h t x y) k=_
    rw [pivotKept,comp,show pivot e.1 f.1 U k.val=e.1 from first_pivot ..,readLine,dif_pos (show key e.1 i.val∈merged e.1 f.1 U V from k.prop)]
    rfl
  · refine Eq.trans (Finset.prod_congr rfl ?_) (collect_policy m F f.1 V b (compulsory t.i y) right)
    intro i _;let k:=secondSlot e.1 f.1 U V i
    have matchT : k=t.slot ↔ i.val=t.i:=⟨fun eq=>congrArg (fun l : Slots e.1 f.1 U V=>l.val.1) eq,fun eq=>Subtype.ext (congrArg (key f.1) eq)⟩
    have notH : k≠h.slot:=fun eq=>distinct_keys reg h.i i.val (congrArg Subtype.val eq.symm)
    have comp : slotCompulsory h t x y k=compulsory t.i y i.val:=by simp [slotCompulsory,compulsory,matchT,notH]
    change pivotKept m F b (slotCompulsory h t x y) k=_
    rw [pivotKept,comp,show pivot e.1 f.1 U k.val=f.1 from second_pivot reg ..,readLine,dif_pos (show key f.1 i.val∈merged e.1 f.1 U V from k.prop)]
    rfl

theorem pinned_plan {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e)
    (t : @Forced (R n) n host e.1 f.1 U V f) (F : @Table (R n) n host e.1 f.1 U V) (x y : Bool) (T : List (Selector (R n)))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (hx : tagged h.partner F x) (hy : tagged t.partner F y)
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈U)
    (right : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈V)
    (members : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i;let D:=indexes (R n) (keepForced b)
    planPay E h t b T x y F=policyProduct (HostTransfer.modelData E).model F e.1 D (compulsory h.i x)*policyProduct (HostTransfer.modelData E).model F f.1 D (compulsory t.i y)*
      (T.map (hitValue (HostTransfer.modelData E).model F)).prod :=by
  intro b D;obtain ⟨nd,_,ord⟩:=ordinary_subset reg b T sub
  unfold planPay
  have eq (k : Slots e.1 f.1 U V) : trialPay (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot e.1 f.1 U k.val) (pairPlan h t b T x y k) (F k)=pivotKept (HostTransfer.modelData E).model F b (slotCompulsory h t x y) k*chosenValue (HostTransfer.modelData E).model F T k.val:=pay_slot E h t F x y T reg common hx hy ord k
  simp_rw [eq]
  rw [Finset.prod_mul_distrib,table_kept _ F h t reg _ x y left right,read_chosen _ F reg T nd members]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
