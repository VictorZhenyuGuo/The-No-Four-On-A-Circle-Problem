import NoFourOnACircleV3_2_SquareLeafComparison

/-! # Identification of the regular formal binomial factors and their root response -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def taggedOccurrence : LineRecords.Record Site→List (Bool×Site)
  | .empty=>[]
  | .first u=>[(false,u)]
  | .second u=>[(true,u)]
  | .both u v=>[(false,u),(true,v)]

def trialAxes (p : Site) (r : LineRecords.Record Site) (forced : Option Bool) :=
  ((taggedOccurrence r).filter (fun t=>decide (t.2≠p))).filterMap (fun t=>if some t.1=forced then none else some (ProbeGraph.axisOf p t.2))

theorem response_factors (m : Model) (d p : Site) (r : LineRecords.Record Site) (forced : Option Bool) :
    m.response d p r true forced=m.response d p r false none*((trialAxes p r forced).map (fun a=>1-m.occupancy a)).prod := by
  let C (t : Bool×Site):=if special d then m.compensate (ProbeGraph.axisOf p t.2) else 1
  let V (t : Bool×Site):=if some t.1≠forced then 1-m.occupancy (ProbeGraph.axisOf p t.2) else 1
  have prod (xs : List (Bool×Site)) :
      Nibble.product (xs.map (fun t=>C t*V t))=Nibble.product (xs.map C)*
      ((xs.filterMap (fun t=>if some t.1=forced then none else some (ProbeGraph.axisOf p t.2))).map (fun a=>1-m.occupancy a)).prod := by
    induction xs with
    | nil =>simp [Nibble.product]
    | cons t xs ih =>
      simp only [List.map_cons,Nibble.product,ih,List.filterMap_cons]
      by_cases eq : some t.1=forced
      · simp [eq,V];ring
      · simp [eq,V];ring
  unfold Model.response
  simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,mul_one,decide_eq_true_eq]
  rw [mul_assoc]
  congr 1
  cases r <;> exact prod _

theorem unforced_axes (p : Site) (r : LineRecords.Record Site) : trialAxes p r none=axisList p r := by
  cases r with
  | empty=>rfl
  | first u=>by_cases h:u=p <;> simp [trialAxes,taggedOccurrence,axisList,unpackRecord,h]
  | second u=>by_cases h:u=p <;> simp [trialAxes,taggedOccurrence,axisList,unpackRecord,h]
  | both u v=>by_cases h:u=p <;> by_cases g:v=p <;> simp [trialAxes,taggedOccurrence,axisList,unpackRecord,h,g]

def regularTestAxes {r n p q U V} (F : @Table r n p q U V) (A : List Axis) (T : List (Selector r)) :=
  (∀s∈T,Disjoint A.toFinset (selectedAxes F s).toFinset) ∧
  T.Pairwise (fun s t=>Disjoint (selectedAxes F s).toFinset (selectedAxes F t).toFinset)

/-- On the regular tuples the occupied ordinary tests factor exactly.
The initial vacancy set is already deduplicated, including the common
compulsory bisector; only accidental coincidences with additional tests
are excluded in this statement. -/
theorem regular_leaf_value {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V)
    (T : List (Selector (R n))) (A : List Axis) (reg : regularTestAxes F A T) :
    signedLeaves F (modelVacancies E) T A=modelVacancies E A.toFinset*
      (T.map (fun s=>1-modelVacancies E (selectedAxes F s).toFinset)).prod := by
  induction T generalizing A with
  | nil =>simp [signedLeaves]
  | cons s T ih =>
    obtain ⟨cross,intern⟩:=reg
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp intern
    have old:=fun t ht=>cross t (List.mem_cons_of_mem s ht)
    have new (t) (ht : t∈T) : Disjoint (A++selectedAxes F s).toFinset (selectedAxes F t).toFinset := by
      rw [List.toFinset_append,Finset.disjoint_union_left];exact ⟨old t ht,head t ht⟩
    rw [signedLeaves,ih A ⟨old,tail⟩,ih _ ⟨new,tail⟩]
    have combine : modelVacancies E (A++selectedAxes F s).toFinset=modelVacancies E A.toFinset*modelVacancies E (selectedAxes F s).toFinset := by
      simp only [modelVacancies,List.toFinset_append,Finset.prod_union (cross s List.mem_cons_self)]
    rw [combine,List.map_cons,List.prod_cons];ring

theorem regular_leaf_slot {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V) (s : Selector (R n)) :
    1-modelVacancies E (selectedAxes F s).toFinset=((selectedAxes F s).map (model E).occupancy).sum := by
  have len:=selected_length F s
  cases h:selectedAxes F s with
  | nil=>simp [modelVacancies]
  | cons a v=>rw [h,List.length_cons] at len;obtain rfl : v=[]:=List.length_eq_zero_iff.mp (by omega);simp [modelVacancies]

end
end NoFourCircle.ThirdLayer.MergedRootLines
