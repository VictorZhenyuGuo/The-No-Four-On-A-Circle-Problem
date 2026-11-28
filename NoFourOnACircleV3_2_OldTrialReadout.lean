import NoFourOnACircleV3_2_SingleTrialReadout
import NoFourOnACircleV3_2_FrozenCleanReads
import NoFourOnACircleV3_2_UnforcedRead

/-! # The one-root old-point indicator and the independent two-colour trial payoff -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine FrozenLine.Local
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem siteRecord_label {L : Finset GridPoint} (W : Option L×Option L) (z : L) (tag : Bool) (hit : hasLabel tag W z) :
    hasSite tag (siteRecord W) (loc z.val) :=by
  cases tag
  · change W.1=some z at hit
    cases y:W.2 <;> simp [siteRecord,hasSite,hit,y,unpackRecord]
  · change W.2=some z at hit
    cases x:W.1 <;> simp [siteRecord,hasSite,hit,x,unpackRecord]

theorem old_readout {c n p U} (E : Construction c n) (F : @Table (R n) n p p U ∅) (i : Index (R n)) (hi : i∈U)
    (z : carrier n p p U (firstSlot p p U ∅ ⟨i,hi⟩).val) (ne : loc z.val≠p) (clean : CleanDemands (demands n p p U ∅ F))
    (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (included : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let k:=firstSlot p p U ∅ ⟨i,hi⟩;let D:=indexes (R n) (keepForced b);let m:=model E
    let old:=hasLabel false (F k) z ∨hasLabel true (F k) z
    (if old then 1 else 0)*lineResponse m F p D*signedLeaves F (modelVacancies E) T (tableAxes F p D)=
      (1-m.occupancy (ProbeGraph.axisOf p (loc z.val)))*∑tag : Bool,roleTablePay E p U (singleOldRole p U k z tag b T) F :=by
  intro b k D m old
  obtain ⟨nd,reg⟩:=single_clean_reads E F clean b T sub
  have one:=single_no_shared E F D T reg nd
  have atI : i∈D:=index_mem i _ (by simp [b,keepForced])
  have raw (tag : Bool):=raw_single_old E F i hi z tag T sub left included
  let a:=ProbeGraph.axisOf p (loc z.val)
  let hit (tag : Bool):=hasLabel tag (F k) z
  have dis : ¬(hit false ∧hit true):=by
    rintro ⟨f,s⟩
    exact diagonal_clean _ clean k z f s
  have cost (tag) (h:hit tag) : policyProduct m F p D (fun _=>none)=
      (1-m.occupancy a)*policyProduct m F p D (compulsory i tag) :=by
    have rd : readLine F p i=siteRecord (F k):=dif_pos k.prop
    apply single_old_vacancy E F clean i tag (loc z.val) ne (rd ▸siteRecord_label _ z tag h) D atI ((List.nodup_finRange _).filter _)
  rw [Fintype.sum_bool,raw true,raw false]
  change (if hit false ∨hit true then (1:ℚ) else 0)*_*_=(1-m.occupancy a)*((if hit true then _ else _)+(if hit false then _ else _))
  by_cases f:hit false
  · have s:¬hit true:=fun s=>dis ⟨f,s⟩
    simp only [f,s,true_or,if_true,if_false,one_mul,zero_add];rw [one,cost false f];ring
  · by_cases s:hit true 
    · simp only [f,s,false_or,if_true,if_false,one_mul,add_zero];rw [one,cost true s];ring
    · simp [f,s]

end
end NoFourCircle.ThirdLayer.MergedRootLines
