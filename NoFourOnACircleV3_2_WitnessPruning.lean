import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_OldSpread

/-! # Summing unexposed marks in an exceptional line configuration -/
namespace NoFourCircle.ThirdLayer.LineWitness
open FirstSource FirstLineGraph PaperScale TwoColourPopulation PopulationTransfer JointPattern
open JointPattern.History
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Project a signed family of line-site choices onto a collection of
witnesses. Uniqueness on each atom removes every unexposed coordinate. -/
theorem project {Ω X Z : Type*} [DecidableEq Z] (out : Finset Ω) (mass : Ω→ℚ)
    (M : Ω→Finset Z) (T : Finset Z) (bad : Finset X) (W : Finset (Finset Z))
    (active : Ω→X→Prop) (coeff : Ω→X→ℚ) (K : ℚ) (Kp : 0≤K) (mp : ∀o∈out,0≤mass o)
    (bound : ∀o∈out,∀x∈bad,|coeff o x|≤K)
    (one : ∀o∈out,∀x∈bad,∀y∈bad,active o x→active o y→x=y)
    (detect : ∀o∈out,∀x∈bad,active o x→∃w∈W,w⊆M o) :
    |∑o∈out,mass o*∑x∈bad,if T⊆M o ∧ active o x then coeff o x else 0|≤
      K*∑w∈W,marginal out mass M (T∪w) := by
  have pointwise (o) (ho : o∈out) :
      |∑x∈bad,if T⊆M o ∧ active o x then coeff o x else 0| ≤
        K*(∑w∈W,event (M o) (T∪w)) := by
    have pos (w : Finset Z) : 0≤event (M o) (T∪w) := by unfold event;split <;> norm_num
    by_cases there : ∃x∈bad,T⊆M o ∧ active o x
    · obtain ⟨x,hx,t,ax⟩:=there
      have z:=Finset.sum_eq_single_of_mem (s:=bad) (f:=fun y=>if T⊆M o ∧ active o y then coeff o y else 0) x hx
        (fun y hy neq=>if_neg (fun hit=>neq (one o ho y hy x hx hit.2 ax)))
      rw [z]
      dsimp only
      rw [if_pos ⟨t,ax⟩]
      obtain ⟨w,hw,found⟩:=detect o ho x hx ax
      have inc:=(Finset.single_le_sum (s:=W) (fun v _=>pos v) hw)
      rw [event,if_pos (Finset.union_subset t found)] at inc
      exact (bound o ho x hx).trans (le_mul_of_one_le_right Kp inc)
    · rw [Finset.sum_eq_zero (fun x hx=>if_neg (fun h=>there ⟨x,hx,h⟩)),abs_zero]
      exact mul_nonneg Kp (Finset.sum_nonneg (fun w _=>pos w))
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑o∈out,mass o*(K*∑w∈W,event (M o) (T∪w)) := by
      apply Finset.sum_le_sum;intro o ho;rw [abs_mul,abs_of_nonneg (mp o ho)]
      exact mul_le_mul_of_nonneg_left (pointwise o ho) (mp o ho)
    _ = K*∑w∈W,marginal out mass M (T∪w) := by
      rw [Finset.mul_sum]
      unfold marginal
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro w _
      apply Finset.sum_congr rfl;intro o _;ring

structure Slot where
  direction : Direction
  root : ThirdLayer.Site
  second : Bool

def marked {n} (E : Experiment n) {ι : Type*} (slots : ι→Slot) (o : E.law.Ω) (x : ι→ThirdLayer.Site) : Prop :=
  ∀i,x i∈(if (slots i).second then E.second o else E.first o)

/-- All unused line coordinates are summed out on the real two-colour
population, even when many of them coincide with the same physical point.
A witness retains the full set T of frozen marks. -/
theorem physical_projection {c n ι} [Fintype ι] (E : Construction c n) (s : ι→Slot)
    (T : Finset ThirdLayer.Site) (bad : Finset (ι→ThirdLayer.Site)) (W : Finset (Finset ThirdLayer.Site))
    (coeff : (asExperiment E).law.Ω→(ι→ThirdLayer.Site)→ℚ) (K : ℚ) (Kp : 0≤K)
    (dirs : ∀i,(s i).direction∈angleSet n) (onLine : ∀x∈bad,∀i,aligned (s i).direction (s i).root (x i)=true)
    (witness : ∀x∈bad,∃w∈W,w⊆Finset.univ.image x)
    (bounded : ∀o∈(asExperiment E).atoms,∀x∈bad,|coeff o x|≤K) :
    let P:=asExperiment E
    |∑o∈P.atoms,P.law.mass o*∑x∈bad,if T⊆oldUnion P o ∧ marked P s o x then coeff o x else 0|≤
      K*∑w∈W,marginal P.atoms P.law.mass (oldUnion P) (T∪w) := by
  let P:=asExperiment E
  apply project _ _ _ _ _ _ _ _ _ Kp (fun o _=>P.law.nonneg o) bounded
  · intro o _ x hx y hy mx my
    have ok:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support o
    funext i
    have a:=mx i;have b:=my i
    cases e : (s i).second
    · simp only [e,Bool.false_eq_true,ite_false] at a b
      exact actual_line_unique _ ok.2.1 _ (dirs i) _ _ a (onLine x hx i) _ b (onLine y hy i)
    · simp only [e,ite_true] at a b
      exact actual_line_unique _ ok.2.2.1 _ (dirs i) _ _ a (onLine x hx i) _ b (onLine y hy i)
  · intro o _ x hx mx
    obtain ⟨w,hw,sub⟩:=witness x hx
    refine ⟨w,hw,?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (sub hz)
    have a:=mx i
    cases e : (s i).second <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at a
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr a)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr a)

theorem physical_witness_bound {c n ι} [Fintype ι] (E : Construction c n) (s : ι→Slot)
    (T : Finset ThirdLayer.Site) (bad : Finset (ι→ThirdLayer.Site)) (W : Finset (Finset ThirdLayer.Site))
    (coeff : (asExperiment E).law.Ω→(ι→ThirdLayer.Site)→ℚ) (K : ℚ) (Kp : 0≤K)
    (dirs : ∀i,(s i).direction∈angleSet n) (onLine : ∀x∈bad,∀i,aligned (s i).direction (s i).root (x i)=true)
    (witness : ∀x∈bad,∃w∈W,w⊆Finset.univ.image x)
    (bounded : ∀o∈(asExperiment E).atoms,∀x∈bad,|coeff o x|≤K)
    (α : 0≤E.α ∧ E.α≤1) (order : ∀w∈W,(T∪w).card≤(B n)^10001) :
    let P:=asExperiment E
    |∑o∈P.atoms,P.law.mass o*∑x∈bad,if T⊆oldUnion P o ∧ marked P s o x then coeff o x else 0|≤
      K*∑w∈W,4*((2*SecondGraph.W E.H)/(n:ℚ))^(T∪w).card := by
  apply (physical_projection E s T bad W coeff K Kp dirs onLine witness bounded).trans
  apply mul_le_mul_of_nonneg_left _ Kp
  apply Finset.sum_le_sum
  intro w hw
  have base : (1:ℚ)<B n := by exact_mod_cast (show 1<B n by have z:=E.window.base;omega)
  have eps : εn n≤1 := (zpow_lt_one_of_neg₀ base (show (-51000:ℤ)<0 by decide)).le
  have pos : 0<(n:ℝ) := by exact_mod_cast E.positive
  have slack : 0≤E.σ := by exact_mod_cast (Real.rpow_nonneg pos.le _).trans E.slack.1
  have npos : 0<(n:ℚ) := by exact_mod_cast E.positive
  have id : E.α/(n:ℚ)=E.μ := by unfold Construction.α;field_simp
  have old:=E.firstLaw
  rw [←id] at old
  exact old_union_spread (asExperiment E) E.α (εn n) ((B n)^10001) α.1 α.2 eps slack old _
    (order w hw) (order w hw)

end
end NoFourCircle.ThirdLayer.LineWitness
