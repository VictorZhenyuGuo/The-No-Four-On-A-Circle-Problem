import NoFourOnACircleV3_3_HostFrozenTableIntegral
import NoFourOnACircleV3_3_HostRegularPlanTable
import NoFourOnACircleV3_3_HostOneRootInventory

/-! # The raw common-line readout on every complete table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

theorem chosen_table_product {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (T : List (Selector r)) (nd : (T.map ticket).Nodup)
    (orient : ∀s∈T,pivot p q U (key s.root s.i)=s.root) (mk : ∀s∈T,key s.root s.i∈merged p q U V) :
    (∏k : Slots p q U V,chosenValue m F T k.val)=(T.map (hitValue m F)).prod :=by
  let S:=(T.map ticket).toFinset;let M:=merged p q U V
  have sub : S⊆M×ˢ(Finset.univ : Finset Bool):=by
    intro z hz;obtain ⟨s,h,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hz);exact Finset.mem_product.mpr ⟨mk s h,Finset.mem_univ _⟩
  have norm : (T.map (hitValue m F)).prod=∏z∈S,ticketValue m F z:=by
    rw [List.prod_toFinset _ nd,List.map_map];congr 1;apply List.map_congr_left;intro s hs
    change hitValue m F s=hitValue m F ⟨pivot p q U (key s.root s.i),s.i,s.label⟩;rw [orient s hs]
  rw [norm,Finset.prod_coe_sort M (chosenValue m F T)]
  change (∏k∈M,∏tag : Bool,if (k,tag)∈S then ticketValue m F (k,tag) else 1)=_
  rw [←Finset.prod_product',←Finset.prod_filter];congr 1;ext z;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h=>sub h)

def keptRead {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (x : Site) (b : Direction) (i : Index r) :=
  if keepForced b (direction r i) then m.response (direction r i) x (readLine F x i) true none else 1

theorem collect_reads {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (x : Site) (b : Direction) (K : Finset (Index r))
    (inc : ∀j∈indexes r (keepForced b),j∈K) :
    (∏j∈K,keptRead m F x b j)=policyProduct m F x (indexes r (keepForced b)) (fun _=>none) :=by
  rw [←Finset.prod_coe_sort K (keptRead m F x b)];exact collect_policy m F x K b (fun _=>none) inc

theorem unpinned_raw {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V) (b : Direction) (T : List (Selector (R n)))
    (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false) (k : Slots p q U V) :
    trialPay (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot p q U k.val) (unpinnedRole k.val b T) (F k)=
       pivotKept (HostTransfer.modelData E).model F b (fun _=>none) k*chosenValue (HostTransfer.modelData E).model F T k.val :=by
  by_cases keep:keepForced b (direction (R n) k.val.1)=true
  · simp [unpinnedRole,keep,trialPay,pivotKept,kept_chosen (HostTransfer.modelData E).model F b T ord _ keep]
  · rw [unpinnedRole,if_neg keep,ordinary_chosen];simp [pivotKept,keep]

def frozenLocal {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (root : Slots p q U V) (dual : Bool) (b : Direction) (k : Slots p q U V) :=
  if k=root then m.response b p (siteRecord (F root)) true none*(if dual then m.response b q (siteRecord (F root)) true none else 1)
  else pivotKept m F b (fun _=>none) k

theorem raw_frozen_factor {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V) (k : Slots p q U V)
    (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) (dual : Bool) (b : Direction) (own : b=direction (R n) k.val.1)
    (T : List (Selector (R n))) (nd : (T.map ticket).Nodup) (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (orient : ∀s∈T,pivot p q U (key s.root s.i)=s.root) (mk : ∀s∈T,key s.root s.i∈merged p q U V) :
    frozenTablePay E k v dual b T F=if F k=v then (∏j,frozenLocal (HostTransfer.modelData E).model F k dual b j)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod else 0 :=by
  by_cases hit:F k=v
  · rw [if_pos hit];unfold frozenTablePay
    have one (j) : commonWeight E k v dual b T j (F j)=frozenLocal (HostTransfer.modelData E).model F k dual b j*chosenValue (HostTransfer.modelData E).model F T j.val :=by
      by_cases eq:j=k
      · subst j
        rw [kept_chosen (HostTransfer.modelData E).model F b T ord _ (by simp [own,keepForced]),mul_one]
        simp [commonWeight,frozenLocal,hit]
      · rw [commonWeight,dif_neg eq,unpinned_raw E F b T ord j,frozenLocal,if_neg eq]
    simp_rw [one];rw [Finset.prod_mul_distrib,chosen_table_product (HostTransfer.modelData E).model F T nd orient mk]
  · rw [if_neg hit];unfold frozenTablePay;exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [commonWeight,hit])

theorem frozen_read_pair {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (i : Index r) (bu : i∈U) (bv : i∈V) (root : Slots p q U V)
    (slot : root=firstSlot p q U V ⟨i,bu⟩) (ne : p≠q) (on : aligned (direction r i) p q=true) :
    let b:=direction r i
    (∏k,frozenLocal m F root true b k)=(∏j∈U,keptRead m F p b j)*(∏j∈V,keptRead m F q b j) :=by
  intro b;subst root
  let k:=firstSlot p q U V ⟨i,bu⟩
  have common : secondSlot p q U V ⟨i,bv⟩=k:=Subtype.ext (Prod.ext rfl ((intercept_iff ..).mpr on).symm)
  have left (j : U) : readLine F p j.val=siteRecord (F (firstSlot p q U V j)):=dif_pos (firstSlot p q U V j).prop
  have right (j : V) : readLine F q j.val=siteRecord (F (secondSlot p q U V j)):=dif_pos (secondSlot p q U V j).prop
  refine (paired_line_product p q ne i on U V bu bv _ 1 _ _ ?_ ?_ ?_).trans (one_mul ..)
  · have keep : keepForced b (direction r i)=true:=by simp [b,keepForced]
    simp only [frozenLocal,ite_true,keptRead,keep,one_mul]
    rw [left ⟨i,bu⟩,right ⟨i,bv⟩,common]
  · intro j neq
    have diff : firstSlot p q U V j≠k:=fun eq=>neq (congrArg (fun k : Slots p q U V=>k.val.1) eq)
    rw [frozenLocal,if_neg diff,pivotKept,first_pivot,keptRead,left];rfl
  · intro j neq
    have diff : secondSlot p q U V j≠k:=fun eq=>neq (congrArg (fun k : Slots p q U V=>k.val.1) eq)
    rw [frozenLocal,if_neg diff,pivotKept,right_pivot_off p q ne i on U V j neq,keptRead,right];rfl

theorem raw_frozen_readout {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V) (i : Index (R n)) (bu : i∈U) (bv : i∈V)
    (k : Slots p q U V) (slot : k=firstSlot p q U V ⟨i,bu⟩) (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val))
    (ne : p≠q) (on : aligned (direction (R n) i) p q=true) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)++
      oneSelectors q (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈V)
    (members : ∀s∈T,(s.root=p∧s.i∈U) ∨(s.root=q∧s.i∈V)) :
    let b:=direction (R n) i;let D:=indexes (R n) (keepForced b);let m:=(HostTransfer.modelData E).model
    frozenTablePay E k v true b T F=if F k=v then
      policyProduct m F p D (fun _=>none)*policyProduct m F q D (fun _=>none)*(T.map (hitValue m F)).prod else 0 :=by
  intro b D m
  obtain ⟨nd,_,ord⟩:=frozen_original p q ne i on T sub
  obtain ⟨orient,mk⟩:=frozen_selected_geometry p q ne i on U V T members ord
  rw [raw_frozen_factor E F k v true b (by rw [slot];rfl) T nd ord orient mk,
    frozen_read_pair m F i bu bv k slot ne on,collect_reads m F p b U left,collect_reads m F q b V right]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
