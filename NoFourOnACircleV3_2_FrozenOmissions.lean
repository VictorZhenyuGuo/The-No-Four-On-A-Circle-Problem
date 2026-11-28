import NoFourOnACircleV3_2_FrozenMomentWindow
import NoFourOnACircleV3_2_ReferenceProduct
import NoFourOnACircleV3_2_TwoLineRoots
import NoFourOnACircleV3_2_OldSpread
/-! # Physical and reference losses from omitted root pairs along a prescribed line -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open SecondGraph JointPattern JointPattern.History BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def frozenMarks (F : LineRecords.Record ThirdLayer.Site) := (unpackRecord F).1.toFinset∪(unpackRecord F).2.toFinset

theorem frozen_mark_count (F : LineRecords.Record ThirdLayer.Site) : (frozenMarks F).card≤2 := by
  apply (Finset.card_union_le _ _).trans
  cases F <;> simp [unpackRecord]

theorem frozen_mass_upper {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (b : Direction) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) :
    let X:=asExperiment E
    (∑o∈X.atoms,if actualRecord b x (X.first o) (X.second o)=F then X.law.mass o else 0)≤
      4*(W E.H/(n:ℚ))^recordSize F := by
  intro X
  let I:=(unpackRecord F).1.toFinset
  let Q:=(unpackRecord F).2.toFinset
  have ic : I.card≤1:= by cases F <;> simp [I,unpackRecord]
  have qc : Q.card≤1:= by cases F <;> simp [Q,unpackRecord]
  have size : I.card+Q.card=recordSize F :=by cases F <;> simp [I,Q,unpackRecord,recordSize]
  have gt : (1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have z:=E.window.base;omega)
  have eps : εn n≤1:=(zpow_lt_one_of_neg₀ gt (by norm_num : (-51000:ℤ)<0)).le
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have np : (n:ℚ)≠0:=by exact_mod_cast (show 0<n from E.positive).ne'
  have id : E.α/(n:ℚ)=E.μ:=by unfold Construction.α;field_simp
  have src:=E.firstLaw;rw [←id] at src
  have big : 1≤(B n)^10001:=Nat.one_le_pow _ _ (by have z:=E.window.base;omega)
  have upper:=all_colours X E.α (εn n) _ α.1 α.2 eps hs src I Q (ic.trans big) (qc.trans big)
  rw [size] at upper
  apply le_trans _ upper
  change _≤∑o∈X.atoms,@ite ℚ ((∀u∈I,u∈X.first o) ∧ ∀v∈Q,v∈X.second o) (Classical.propDecidable _) (X.law.mass o) 0
  apply Finset.sum_le_sum
  intro j _
  by_cases h : actualRecord b x (X.first j) (X.second j)=F
  · have observed : unpackRecord (actualRecord b x (X.first j) (X.second j))=
        ((X.first j).find? (aligned b x),(X.second j).find? (aligned b x)) := by
      unfold actualRecord
      cases (X.first j).find? (aligned b x) <;> cases (X.second j).find? (aligned b x) <;> rfl
    rw [h] at observed
    have a (y) (hy : y∈I) : y∈X.first j:=List.mem_of_find?_eq_some ((congrArg Prod.fst observed).symm.trans (Option.mem_toFinset.mp hy))
    have z (y) (hy : y∈Q) : y∈X.second j:=List.mem_of_find?_eq_some ((congrArg Prod.snd observed).symm.trans (Option.mem_toFinset.mp hy))
    rw [if_pos h,if_pos ⟨a,z⟩]
  · rw [if_neg h];split <;> first | exact X.law.nonneg _ | rfl

theorem frozen_actual_loss {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    let X:=asExperiment E
    let m:=model E
    let L:=(grid n).filter (fun y=>aligned b x y=true)
    let M:=frozenMarks F
    let O:=∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),∑o∈X.atoms,if actualRecord b x (X.first o) (X.second o)=F then
      X.law.mass o*m.actual (X.first o) (X.second o) p*m.actual (X.first o) (X.second o) q else 0
    |O|/(n:ℚ)^2≤36*((2:ℚ)^512*(9*E.H)^4)^2*(W E.H)^recordSize F/(n:ℚ)^(recordSize F+1) := by
  intro X m L M O
  let s:=recordSize F
  let C:=(2:ℚ)^512*(9*E.H)^4
  let P:=4*(W E.H/(n:ℚ))^s
  have p0 : 0≤P:=by dsimp only [P,W];positivity [E.width]
  have bound:=TwoLineRoots.actual_omission X.atoms X.law.mass (fun o _=>X.law.nonneg o) X.first X.second m b x F L M n E.positive
    (row_length E x b hb) (frozen_mark_count F) C P (fun o _ z hz=>square_weight_cap E α β (X.first o) (X.second o) z (Finset.mem_filter.mp hz).1)
    (frozen_mass_upper E α b x F) p0
  apply bound.trans_eq
  dsimp only [P,C,s]
  rw [div_pow,pow_succ]
  ring

theorem density_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |(model E).recordDensity b x F|≤E.H := by
  let m:=model E
  have l:=lambda_range E b x hb
  have prod (a : ℚ) (h : 0≤a ∧ a≤1) : 0≤a*m.lambda b x ∧ a*m.lambda b x≤1:=
    ⟨mul_nonneg h.1 l.1,(mul_le_mul h.2 l.2 l.1 zero_le_one).trans_eq (one_mul 1)⟩
  have skip (a : ℚ) (h : 0≤a ∧ a≤1) : |1-a*m.lambda b x|≤1 := by
    have t:=prod a h
    rw [abs_of_nonneg (sub_nonneg.mpr t.2)]; linarith only [t.1]
  have a1 : |E.α|≤1:=(abs_of_nonneg α.1).le.trans α.2
  have b1 : |E.β|≤1:=(abs_of_nonneg β.1).le.trans β.2
  have h1 : 1≤E.H:=by linarith only [E.width]
  have mulOne {c d : ℚ} (a : |c|≤1) (b : |d|≤1) : |c*d|≤1:=by rw [abs_mul];exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  cases F with
  | empty=>exact (mulOne (skip _ α) (skip _ β)).trans h1
  | first u=>exact (mulOne a1 (skip _ β)).trans h1
  | second v=>exact (mulOne b1 (skip _ α)).trans h1
  | both u v=>
    have ker : |m.K b u v|≤E.H:=by
      unfold Model.K;split
      · have c:=AxisAssignments.AllLine.grid_kernel_bounds n E.width (point u) (point b) (point v)
        exact (abs_of_nonneg c.1).le.trans c.2
      · simpa using h1
    change |(E.α*E.β)*m.K b u v|≤_
    rw [abs_mul]
    exact (mul_le_mul (mulOne a1 b1) ker (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem frozen_formal_loss {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (b : Direction) (hb : b∈(model E).dirs)
    (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    let m:=model E
    let L:=(grid n).filter (fun y=>aligned b x y=true)
    let M:=frozenMarks F
    let O:=∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),
      m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F
    |O|/(n:ℚ)^2 ≤ 9*E.H*(referenceCap E.H)^2/(n:ℚ)^(recordSize F+1) := by
  intro m L M O
  let C:=E.H*(referenceCap E.H)^2/(n:ℚ)^recordSize F
  have h0 : 0≤E.H:=by linarith only [E.width]
  have c0 : 0≤C:=by dsimp only [C];positivity
  have n0 : (0:ℚ)<n:=by exact_mod_cast E.positive
  have one (p) (hp : p∈L) (q) (hq : q∈L.filter (TwoLineRoots.bad M p)) :
      |m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F|≤C := by
    have pc:=square_reference_cap E α β gate p (Finset.mem_filter.mp hp).1 (.fixed b F)
    have qc:=square_reference_cap E α β gate q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1 (.fixed b F)
    rw [abs_div,abs_of_nonneg (pow_nonneg n0.le _),abs_mul,abs_mul,mul_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg n0.le _)
    rw [sq]
    exact mul_le_mul (density_cap E α β b hb x F) (mul_le_mul pc qc (abs_nonneg _) ((abs_nonneg _).trans pc))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h0
  have ct : (∑p∈L,(L.filter (TwoLineRoots.bad M p)).card)≤9*n := by
    have z:=TwoLineRoots.omitted_pairs L M
    have t:=frozen_mark_count F
    have le : M.card^2≤4 :=by change (frozenMarks F).card^2≤4; nlinarith only [t,Nat.mul_le_mul t t]
    have t' : M.card≤2:=t
    exact z.trans ((Nat.mul_le_mul (row_length E x b hb) (by omega : 1+2*M.card+M.card^2≤9)).trans_eq (Nat.mul_comm _ _))
  have outer:=Finset.abs_sum_le_sum_abs (fun p=>∑q∈L.filter (TwoLineRoots.bad M p),
      m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F) L
  have both:=outer.trans (Finset.sum_le_sum (fun p hp=>(Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (one p hp))))
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Nat.cast_sum] at both
  have paid:=both.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ct : ((∑p∈L,(L.filter (TwoLineRoots.bad M p)).card:ℕ):ℚ)≤9*n) c0)
  apply (div_le_div_of_nonneg_right paid (sq_nonneg _)).trans_eq
  dsimp only [C]
  rw [pow_succ];field_simp;ring

end
end NoFourCircle.ThirdLayer.SquareReference
