import NoFourOnACircleV3_2_SingleBudget
import NoFourOnACircleV3_2_FrozenDiscrepancy
/-! # The true independent reference for each of the three first-moment root conditions -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def RootCondition.lift {c n} (v : RootCondition) (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (f : Policy→ℚ) : ℚ :=
  match v with
  | .free=>f .free
  | .record x F=>(model E).recordDensity b x F/(n:ℚ)^recordSize F*f (.fixed b F)
  | .old u=>(1-(model E).occupancy (ProbeGraph.axisOf p u))/(n:ℚ)*(E.α*f (.partner b false u)+E.β*f (.partner b true u))

def singleRef {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) :=
  v.lift E p b (fun r=>(model E).reference p r)

def singleRetained {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) :=
  v.lift E p b (fun r=>retainedReference (model E) p r b)

def singleSlots {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) :=
  (remainingSlots p (keepForced b) (model E).dirs).map (referenceSlot E)

def singleIndependent {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) (k : ℕ) (next : Bool) : ℚ :=
  singleRetained E p b v * (if next then Bonferroni.elementary (singleSlots E p b) k else Bonferroni.alternate (singleSlots E p b) k)

theorem single_evaluation {c n} (E : Construction c n) (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (v : RootCondition) :
    singleRef E p b v=singleRetained E p b v*Bonferroni.survive (singleSlots E p b) := by
  cases v with
  | free=>exact reference_product E p hp b .free trivial
  | record x F=>
    simp only [singleRef,singleRetained,RootCondition.lift,reference_product E p hp b (.fixed b F) rfl,singleSlots]
    ring
  | old u=>
    simp only [singleRef,singleRetained,RootCondition.lift,reference_product E p hp b (.partner b false u) rfl,
      reference_product E p hp b (.partner b true u) rfl,singleSlots];ring

theorem single_retained_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) :
    |singleRetained E p b v|≤2*E.H*referenceCap E.H/(n:ℚ)^v.size := by
  let R:=referenceCap E.H
  let m:=model E
  let f:=fun r=>retainedReference m p r b
  have bound (r : Policy) : |f r|≤R:=filtered_reference_cap E α β gate p hp r _ List.filter_sublist
  have h1 : 1≤E.H:=by linarith only [E.width]
  have h0:=zero_le_one.trans h1
  have rc : 0≤R:=(abs_nonneg _).trans (bound .free)
  have c : R≤E.H*R:=le_mul_of_one_le_left rc h1
  have nr : (0:ℚ)≤n:=Nat.cast_nonneg _
  cases v with
  | free=>
    change |f .free|≤2*E.H*R/(n:ℚ)^0
    simp only [pow_zero,div_one]
    exact (bound .free).trans (by linarith only [c,mul_nonneg h0 rc])
  | record x F=>
    change |m.recordDensity b x F/(n:ℚ)^recordSize F*f (.fixed b F)|≤_
    rw [abs_mul,abs_div,abs_of_nonneg (pow_nonneg nr (recordSize F))]
    have a:=div_le_div_of_nonneg_right (density_cap E α β b hb x F) (pow_nonneg nr (recordSize F))
    have z:=mul_le_mul a (bound (.fixed b F)) (abs_nonneg _) (div_nonneg h0 (by positivity))
    apply z.trans
    change E.H/(n:ℚ)^recordSize F*R≤2*E.H*R/(n:ℚ)^recordSize F
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg h0 rc]) (by positivity)
  | old u=>
    let a:=ProbeGraph.axisOf p u
    let g (z : Bool):=f (.partner b z u)
    change |(1-m.occupancy a)/(n:ℚ)*(E.α*g false+E.β*g true)|≤2*E.H*R/(n:ℚ)^1
    have term (t : ℚ) (ok : 0≤t ∧ t≤1) (z) : |t*g z|≤R:= by rw [abs_mul,abs_of_nonneg ok.1];exact (mul_le_mul ok.2 (bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have inner:=(abs_add_le ..).trans (add_le_add (term _ α false) (term _ β true))
    rw [pow_one,abs_mul,abs_div,abs_of_nonneg nr]
    apply (mul_le_mul (div_le_div_of_nonneg_right (gate a) nr) inner (abs_nonneg _) (div_nonneg zero_le_one nr)).trans
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by linarith only [c]) nr

private theorem oneSlotBounds {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (k : ℕ) :
    let J:=singleSlots E p b
    |Bonferroni.survive J-Bonferroni.alternate J k|≤(256:ℚ)^k/k.factorial ∧
      |Bonferroni.elementary J k|≤(256:ℚ)^k/k.factorial := by
  intro J
  have valid (y) (hy : y∈J) : 0≤y ∧ y≤1:=by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hy;exact valid_slot E α β p hp b t ht
  have rem:=Bonferroni.independent_remainder J valid k
  have ez:=(abs_nonneg _).trans rem
  have tot : J.sum≤256 := (slot_sum E α β p hp b).trans (by norm_num)
  have nn (x) (hx : x∈J) :=(valid x hx).1
  have fac : ∀l,Bonferroni.factorial l=l.factorial:=by intro l;induction l with
    | zero=>rfl
    | succ l ih=>simp only [Bonferroni.factorial,ih,Nat.factorial_succ,Nat.mul_comm]
  have upper:=(Bonferroni.elementary_factorial_bound J nn k).trans (pow_le_pow_left₀ (List.sum_nonneg nn) tot k)
  rw [fac,mul_comm] at upper
  have et:=(le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℚ)<k.factorial)).mpr upper
  exact ⟨rem.trans et,(abs_of_nonneg ez).le.trans et⟩

theorem single_reference_bounds {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (p : ThirdLayer.Site) (hp : p∈grid n)
    (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) (k : ℕ) :
    let B:=(2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial))/(n:ℚ)^v.size
    |singleRef E p b v-singleIndependent E p b v k false|≤B ∧ |singleIndependent E p b v k true|≤B := by
  intro B
  let Z:=singleRetained E p b v
  let J:=singleSlots E p b
  have cap:=single_retained_cap E α β gate p hp b hb v
  have nn:=(abs_nonneg _).trans cap
  have est:=oneSlotBounds E α β p hp b k
  have pay (y : ℚ) (hy : |y|≤(256:ℚ)^k/k.factorial) : |Z*y|≤B := by
    rw [abs_mul];exact (mul_le_mul cap hy (abs_nonneg _) nn).trans_eq (by dsimp [B];ring)
  constructor
  · rw [single_evaluation E p hp b v]
    change |Z*Bonferroni.survive J-Z*Bonferroni.alternate J k|≤B
    rw [←mul_sub];exact pay _ est.1
  · exact pay _ est.2
end
end NoFourCircle.ThirdLayer.SquareReference
