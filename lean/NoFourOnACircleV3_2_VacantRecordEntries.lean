import NoFourOnACircleV3_2_MarkedSharedVacancy
import NoFourOnACircleV3_2_RegularRecords

/-! # The genuine diagram coefficient for a regular frozen-record branch -/
namespace NoFourCircle.FrozenLine
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale RegularDensity
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

def oldMarks {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀i,Entry (r i)) :=
  (totalFirst (patternBlocks r u)).map loc
def newMarks {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀i,Entry (r i)) :=
  (totalSecond (patternBlocks r u)).map loc

private theorem restore (X : List GridPoint) : (X.map loc).map point=X := by
  simp only [List.map_map,show point ∘ loc=id from rfl,List.map_id]

def refVacancies {c n} (E : Construction c n) (normal : Axis→GridPoint) (A : Finset Axis) : ℚ :=
  ∏a∈A,(1-∑g∈physicalBase n a,chordWeight n E.H E.α E.β normal a g)

def entryError {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (u : ∀i,Entry (r i)) (A : Finset Axis) :=
  (∑S∈A.powerset,queryError E (oldMarks r u) (newMarks r u) S)/(n:ℝ)^(arity r u)

theorem vacancy_entry {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (law : PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (u : ∀i,Entry (r i)) (reg : regular r u)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (A : Finset Axis)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (free : freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList) (dim : arity r u+2*A.card≤R n)
    (small : 2*W E.H≤n) (cut : ((oldMarks r u).toFinset∪(newMarks r u).toFinset).card+4≤(B n)^10001)
    (clean : ∀a∈A,∀g∈physicalBase n a,¬ends g⊆(oldMarks r u).toFinset∪(newMarks r u).toFinset) :
    let I:=oldMarks r u
    let Q:=newMarks r u
    let ref:=refVacancies E (fun a=>point (direction (R n) (slot a))) A
    ((|vacancyMass E I Q A - (∏i,atom E.α E.β E.H (u i).1 (u i).2)*ref|:ℚ):ℝ)≤entryError E r u A := by
  let bs:=patternBlocks r u
  let X:=totalFirst bs
  let Y:=totalSecond bs
  let I:=oldMarks r u
  let Q:=newMarks r u
  let ref:=refVacancies E (fun a=>point (direction (R n) (slot a))) A
  let atoms:=∏i,atom E.α E.β E.H (u i).1 (u i).2
  let k:=arity r u
  have lex : I.map point=X:=restore X
  have ley : Q.map point=Y:=restore Y
  have ei : I.length=X.length:=List.length_map loc
  have eq : Q.length=Y.length:=List.length_map loc
  have incl : k=I.length+Q.length:=by rw [ei,eq];rfl
  have ok : PaperCompatible n (R n) (markSet I) (markSet Q) := by
    unfold markSet;rw [lex,ley]; exact reg.2.2.1
  have inj : Function.Injective loc:=fun _ _ s=>congrArg point s
  have h:=fixed_mark_vacancies E law ai bi slot off I Q A axes (reg.1.map inj) (reg.2.1.map inj) ok free (incl ▸dim) small cut clean
  dsimp only at h ⊢
  rw [←incl] at h
  have nn : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have normalized : (n:ℚ)^k*atoms=LocalProbeLoss.leading n E.H E.α E.β I Q := by
    rw [show atoms=RegularDensity.density n E.H (E.α/n) (E.β/n) X Y from (regular_atom_product E r hd u reg).symm]
    dsimp only [LocalProbeLoss.leading,RegularDensity.density]
    rw [lex,ley,ei,eq,show k=X.length+Y.length from rfl,pow_add,div_pow,div_pow];field_simp
  let V:=vacancyMass E I Q A
  have pos : 0<(n:ℝ)^k:=pow_pos (by exact_mod_cast E.positive) _
  change |(n:ℝ)^k*(V:ℝ)-((LocalProbeLoss.leading n E.H E.α E.β I Q*ref:ℚ):ℝ)|≤_ at h
  rw [←normalized,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_assoc,←mul_sub,abs_mul,abs_of_pos pos] at h
  apply (le_div_iff₀ pos).mpr
  rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,mul_comm]
  exact h

/-- Summation of the signed regular entries. The active axes may depend
on every individual expanded line configuration. -/
theorem signed_vacancy_entries {ι : Type*} [Fintype ι] {c n} (E : Construction c n)
    (r : ι→Demand n) (F : Finset (∀i,Entry (r i))) (A : (∀i,Entry (r i))→Finset Axis)
    (normal : (∀i,Entry (r i))→Axis→GridPoint)
    (bound : ∀u∈F, ((|vacancyMass E (oldMarks r u) (newMarks r u) (A u)-
       (∏i,atom E.α E.β E.H (u i).1 (u i).2)*refVacancies E (normal u) (A u)|:ℚ):ℝ)≤entryError E r u (A u)) :
    let C:=fun u=>∏i,coeff (r i) (u i)
    ((|(∑u∈F,C u*vacancyMass E (oldMarks r u) (newMarks r u) (A u))-
       ∑u∈F,C u*((∏i,atom E.α E.β E.H (u i).1 (u i).2))*refVacancies E (normal u) (A u)|:ℚ):ℝ) ≤
       ∑u∈F,(|C u|:ℚ)*entryError E r u (A u) := by
  intro C
  rw [←Finset.sum_sub_distrib,Rat.cast_abs,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u hu
  rw [mul_assoc,←mul_sub,Rat.cast_mul,abs_mul,Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast bound u hu

end
end NoFourCircle.FrozenLine
