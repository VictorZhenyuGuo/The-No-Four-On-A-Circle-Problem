import NoFourOnACircleV3_2_IndependentBonferroni
import NoFourOnACircleV3_2_SquareReferenceWeights
/-! # Exact two-root reference products and their factorially small omitted tail -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections RootTestGeometry RootTestVariance
open PaperScale PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def fitsDirection (d : Direction) : Policy→Prop
  | .free=>True
  | .fixed b _ | .partner b _ _ => b=d

def retainedReference (m : Model) (p : ThirdLayer.Site) (policy : Policy) (b : Direction) :=
  filteredReference m p policy (m.dirs.filter (keepForced b))

def jointSlots {c n} (E : Construction c n) (p q : ThirdLayer.Site) (b d : Direction) : List ℚ :=
  ((remainingSlots p (keepForced b) (model E).dirs++remainingSlots q (keepForced d) (model E).dirs).map (referenceSlot E))

theorem reference_product {c n} (E : Construction c n) (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (r : Policy)
    (fit : fitsDirection b r) :
    let m:=model E
    m.reference p r=retainedReference m p r b*Bonferroni.survive ((remainingSlots p (keepForced b) m.dirs).map (referenceSlot E)) := by
  intro m
  let f:=policyFactor m p r
  have ordinary (d) (hd : d∈m.dirs) (h : keepForced b d=false) :
      f d=(1-referenceSlot E ⟨p,d,false⟩)*(1-referenceSlot E ⟨p,d,true⟩) := by
    have s:=keepForced_full b d h
    have ne : d≠b:=by simpa [keepForced,s] using h
    have v : f d=m.freeResponse d p:=by cases r <;> simp_all [f,policyFactor,fitsDirection]
    rw [v];exact ordinary_response_exact E p d hp hd s
  have identity (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      Nibble.product (ds.map f)=Nibble.product ((ds.filter (keepForced b)).map f)*
        Bonferroni.survive ((remainingSlots p (keepForced b) ds).map (referenceSlot E)) := by
    induction ds with
    | nil=>simp [Nibble.product,Bonferroni.survive,remainingSlots]
    | cons d ds ih=>
      have tail:=ih (fun y hy=>sub y (List.mem_cons_of_mem d hy))
      cases t : keepForced b d with
      | true=>
        simp only [List.map_cons,Nibble.product,List.filter_cons,t,ite_true,remainingSlots,List.flatMap_cons,List.nil_append] at tail ⊢
        rw [tail];ring
      | false=>
        have one:=ordinary _ (sub _ List.mem_cons_self) t
        simp only [List.map_cons,Nibble.product,List.filter_cons,t,Bool.false_eq_true,ite_false,remainingSlots,List.flatMap_cons,List.cons_append,List.nil_append] at tail ⊢
        rw [tail,one]
        simp only [Bonferroni.survive,List.map_cons,List.prod_cons]
        ring
  have full : m.reference p r=Nibble.product (m.dirs.map f)/(2*m.G p):=by cases r <;> rfl
  rw [full,identity m.dirs (fun _ h=>h)]
  unfold retainedReference filteredReference
  dsimp only [f]
  ring

theorem joint_product {c n} (E : Construction c n) (p q : ThirdLayer.Site) (hp : p∈grid n) (hq : q∈grid n)
    (b d : Direction) (r s : Policy) (rf : fitsDirection b r) (sf : fitsDirection d s) :
    let m:=model E
    m.reference p r*m.reference q s=(retainedReference m p r b*retainedReference m q s d)*Bonferroni.survive (jointSlots E p q b d) := by
  intro m
  rw [reference_product E p hp b r rf,reference_product E q hq d s sf]
  simp only [jointSlots,Bonferroni.survive,List.map_append,List.prod_append]
  ring

theorem valid_slot {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (t : Test)
    (ht : t∈remainingSlots p (keepForced b) (model E).dirs) : 0≤referenceSlot E t ∧ referenceSlot E t≤1 := by
  obtain ⟨d,hd,k⟩:=List.mem_flatMap.mp ht
  cases f : keepForced b d with
  | true => simp [f] at k
  | false =>
    have sp:=keepForced_full b d f
    have bd (i : Bool) :=slot_bounds E α β p hp d hd sp i
    have zs:=local_ordinary E p d hp hd sp
    have big : ordinaryDensity (model E) d p≤1:=by linarith only [zs.2.1]
    simp only [f,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact ⟨(bd _).1,(bd _).2.trans big⟩

/-- The actual two independent formal responses are truncated at the first
omitted order k. Both roots can use fixed records or forced marks, and may
have different retained directions. -/
theorem joint_reference_cut {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1)
    (p q : ThirdLayer.Site) (hp : p∈grid n) (hq : q∈grid n)
    (b d : Direction) (r s : Policy) (rf : fitsDirection b r) (sf : fitsDirection d s) (k : ℕ) :
    let m:=model E
    let C:=retainedReference m p r b*retainedReference m q s d
    let J:=jointSlots E p q b d
    (Nat.factorial k:ℚ)*|m.reference p r*m.reference q s-C*Bonferroni.alternate J k|≤
      (referenceCap E.H)^2*(256:ℚ)^k := by
  intro m C J
  have valid (x) (hx : x∈J) : 0≤x ∧ x≤1 := by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
    exact (List.mem_append.mp ht).elim (valid_slot E α β p hp b t) (valid_slot E α β q hq d t)
  have approx:=Bonferroni.independent_remainder J valid k
  have fact : ∀l,Bonferroni.factorial l=Nat.factorial l := by
    intro l;induction l with
    | zero=>rfl
    | succ l ih=>simp only [Bonferroni.factorial,Nat.factorial_succ,ih,Nat.mul_comm]
  have count:=square_ordinary_factorial E α β p q hp hq b d k
  change (Bonferroni.factorial k:ℚ)*Bonferroni.elementary J k≤256^k at count
  rw [fact] at count
  have oneCap (y : ThirdLayer.Site) (hy : y∈grid n) (z : Direction) (v : Policy) :
      |retainedReference m y v z|≤referenceCap E.H :=
    filtered_reference_cap E α β gate y hy v _ (List.filter_sublist ..)
  have rc : 0≤referenceCap E.H := (abs_nonneg _).trans (oneCap p hp b r)
  have ccap : |C|≤referenceCap E.H^2 := by
    rw [sq];dsimp only [C];rw [abs_mul]
    exact mul_le_mul (oneCap p hp b r) (oneCap q hq d s) (abs_nonneg _) rc
  rw [joint_product E p q hp hq b d r s rf sf]
  change (k.factorial:ℚ)*|C*Bonferroni.survive J-C*Bonferroni.alternate J k|≤_
  rw [←mul_sub,abs_mul,mul_left_comm]
  have withFacts:= (mul_le_mul_of_nonneg_left approx (Nat.cast_nonneg _)).trans count
  exact mul_le_mul ccap withFacts (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (sq_nonneg _)

end
end NoFourCircle.ThirdLayer.SquareReference
