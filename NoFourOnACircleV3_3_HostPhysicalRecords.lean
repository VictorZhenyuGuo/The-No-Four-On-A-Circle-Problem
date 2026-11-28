import NoFourOnACircleV3_2_WitnessPruning
import NoFourOnACircleV3_3_HostRecordComparison
import NoFourOnACircleV3_3_HostSpread

/-! # Witness bounds for the actual complete-record signed expansion -/
namespace NoFourCircle.HostFrozenLine
open RootTestVariance FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
open JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable

def stamp {ι : Type*} {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) := fun i=>((u i).1.isSome,(u i).2.isSome)

def needed {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  ((totalFirst (patternBlocks r u)).toFinset∪(totalSecond (patternBlocks r u)).toFinset).image loc

def active {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (o : E.population.Ω) (u : ∀i,Entry (r i)) : Prop :=
  (∀x∈totalFirst (patternBlocks r u),x∈(E.population.outcome o).1) ∧
  (∀x∈totalSecond (patternBlocks r u),x∈(E.population.outcome o).2)

private theorem hit {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (o) (u : ∀i,Entry (r i))
    (on : active E r o u) : needed r u⊆HostTransfer.oldUnion E o := by
  intro y hy;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
  rcases Finset.mem_union.mp hp with a|b
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,on.1 _ (List.mem_toFinset.mp a),rfl⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,on.2 _ (List.mem_toFinset.mp b),rfl⟩))

private theorem unique {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n))
    (o) (x y : ∀i,Entry (r i)) (same : stamp r x=stamp r y) (ax : active E r o x) (ay : active E r o y) : x=y := by
  have ent (u : ∀i,Entry (r i)) (a : active E r o u) (i) (v : line n host (r i).d (r i).p) :
      ((u i).1=some v→(observed E (r i).d (r i).p o).1=some v) ∧ ((u i).2=some v→(observed E (r i).d (r i).p o).2=some v) := by
    have bi : block (u i)∈patternBlocks r u:=List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
    refine ⟨fun z=>(observed_hits E _ _ (hd i) o v).1.mpr (a.1 _ (List.mem_flatMap.mpr ⟨block (u i),bi,by simp [block,points,z]⟩)),
      fun z=>(observed_hits E _ _ (hd i) o v).2.mpr (a.2 _ (List.mem_flatMap.mpr ⟨block (u i),bi,by simp [block,points,z]⟩))⟩
  have recover {α : Type} (x y mark : Option α) (s : x.isSome=y.isSome)
      (a : ∀z,x=some z→mark=some z) (b : ∀z,y=some z→mark=some z) : x=y := by
    cases x with
    | none => cases y <;> simp_all
    | some x => cases y with
                | none => simp at s
                | some y => exact (a x rfl).symm.trans (b y rfl)
  funext i;have eq:=congrFun same i
  have f : (x i).1.isSome=(y i).1.isSome:=congrArg Prod.fst eq
  have g : (x i).2.isSome=(y i).2.isSome:=congrArg Prod.snd eq
  exact Prod.ext (@recover ↥(line n host (r i).d (r i).p) _ _ _ f (fun v=>(ent x ax i v).1) (fun v=>(ent y ay i v).1))
    (@recover ↥(line n host (r i).d (r i).p) _ _ _ g (fun v=>(ent x ax i v).2) (fun v=>(ent y ay i v).2))

theorem cylinder {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i)) :
    trueEntry E r u=∑o∈HostTransfer.atoms E,if active E r o u then E.population.mass o else 0 := by
  unfold HostTransfer.atoms;rw [Finset.sum_filter];unfold trueEntry HostPopulation.Construction.prob Population.average
  apply Finset.sum_congr rfl;intro o _
  let P:=E.population
  change P.mass o*(occurs _ (P.outcome o).1*occurs _ (P.outcome o).2)=(if 0<P.mass o then if active E r o u then P.mass o else 0 else 0)
  by_cases pos : 0<P.mass o
  · rw [if_pos pos];unfold active;dsimp only [P]
    simp only [occurs,List.all_eq_true,decide_eq_true_eq]
    split_ifs <;> simp_all
  · rw [if_neg pos];have z :P.mass o=0:=le_antisymm (not_lt.mp pos) (P.nonneg o)
    change P.mass o*_=0;rw [z,zero_mul]

/-- Project an arbitrary subcollection of choices from one signed branch.
Each exposed line label has at most one possible value in every outcome.
The exponent is exactly the number of distinct frozen-plus-witness sites. -/
theorem physical_record_witness {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (bad : Finset (∀i,Entry (r i))) (status : ι→Bool×Bool)
    (branch : ∀u∈bad,stamp r u=status) (T : Finset ThirdLayer.Site) (pinned : ∀u∈bad,T⊆needed r u)
    (W : Finset (Finset ThirdLayer.Site)) (witness : ∀u∈bad,∃w∈W,w⊆needed r u)
    (G : (∀i,Entry (r i))→ℚ) (K : ℚ) (kp : 0≤K) (bounded : ∀u∈bad,|G u|≤K)
    (a0 : 0≤E.α) (a1 : E.α≤1) (order : ∀w∈W,(T∪w).card≤(B n)^10001) :
    |∑u∈bad,G u*trueEntry E r u|≤K*∑w∈W,4*((2*SecondGraph.W E.H)/(n:ℚ))^(T∪w).card := by
  have eq : (∑u∈bad,G u*trueEntry E r u)=∑o∈(HostTransfer.atoms E),E.population.mass o*∑u∈bad,if T⊆HostTransfer.oldUnion E o ∧ active E r o u then G u else 0 := by
    simp_rw [cylinder,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro o _
    apply Finset.sum_congr rfl;intro u hu
    by_cases a : active E r o u
    · rw [if_pos a,if_pos ⟨(pinned u hu).trans (hit E r o u a),a⟩];exact mul_comm ..
    · rw [if_neg a,if_neg (fun h=>a h.2),mul_zero,mul_zero]
  rw [eq]
  apply (ThirdLayer.LineWitness.project (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) T bad W (active E r) (fun _ u=>G u) K kp
    (fun o _=>E.population.nonneg o) (fun _ _=>bounded)
    (fun o _ x hx y hy=>unique E r hd o x y ((branch x hx).trans (branch y hy).symm))
    (fun o _ u hu a=>by obtain ⟨v,hv,sub⟩:=witness u hu;exact ⟨v,hv,sub.trans (hit E r o u a)⟩)).trans
  apply mul_le_mul_of_nonneg_left _ kp;apply Finset.sum_le_sum;intro w hw
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ml : 0≤E.μ := by unfold HostPopulation.Construction.α at a0;exact nonneg_of_mul_nonneg_right a0 (by exact_mod_cast E.positive : (0:ℚ)<n)
  have nm : (n:ℚ)*E.μ≤1 := a1
  exact HostTransfer.old_union_spread E ml nm hs _ (order w hw) (order w hw)


end
end NoFourCircle.HostFrozenLine
