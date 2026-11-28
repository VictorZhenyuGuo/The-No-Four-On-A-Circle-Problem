import NoFourOnACircleV3_3_HostFixedMarkVacancies
import NoFourOnACircleV3_3_HostRegularRecords

/-! # The genuine diagram coefficient for a regular frozen-record branch -/
namespace NoFourCircle.HostFrozenLine
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale HostRegularDensity HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

def oldMarks {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  (totalFirst (patternBlocks r u)).map loc
def newMarks {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  (totalSecond (patternBlocks r u)).map loc

theorem marks_inside {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :
    (∀x∈oldMarks r u,point x∈host) ∧ (∀y∈newMarks r u,point y∈host) := by
  have mark (i : ι) (v : Option (line n host (r i).d (r i).p)) (p : GridPoint) (hp : p ∈ points v) : p ∈ host := by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp
    exact ((HostKernel.mem_line n host (r i).d (r i).p x.val).mp (List.mem_toFinset.mp x.property)).2.2
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    obtain ⟨b,hb,hp⟩:=List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
    exact mark i (u i).1 p hp
  · intro y hy
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hy
    obtain ⟨b,hb,hp⟩:=List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
    exact mark i (u i).2 p hp

private theorem restore (X : List GridPoint) : (X.map loc).map point=X := by
  simp only [List.map_map,show point ∘ loc=id from rfl,List.map_id]

def refVacancies {c n host} (E : HostPopulation.Construction c n host) (normal : Axis→GridPoint) (A : Finset Axis) : ℚ :=
  ∏a∈A,(1-∑g∈HostProbe.physicalBase n host a,HostProbe.chordWeight n host E.H E.α E.β normal a g)

def entryError {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i)) (A : Finset Axis) :=
  (∑S∈A.powerset,queryError E (oldMarks r u) (newMarks r u) S)/(n:ℝ)^(arity r u)

theorem vacancy_entry {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (u : ∀i,Entry (r i)) (reg : regular r u)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (A : Finset Axis)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (free : freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList) (dim : arity r u+2*A.card≤R n)
    (small : 2*W E.H≤n) (cut : ((oldMarks r u).toFinset∪(newMarks r u).toFinset).card+4≤(B n)^10001)
    (clean : ∀a∈A,∀g∈ThirdLayer.LocalProbeLoss.physicalBase n a,¬ends g⊆(oldMarks r u).toFinset∪(newMarks r u).toFinset) :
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
  have h:=fixed_mark_vacancies E law ai bi slot off I Q A axes (reg.1.map inj) (reg.2.1.map inj) ok free (incl ▸dim) (marks_inside r u).1 (marks_inside r u).2 small cut clean
  dsimp only at h ⊢
  rw [←incl] at h
  have nn : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have normalized : (n:ℚ)^k*atoms=HostProbe.leading n host E.H E.α E.β I Q := by
    rw [show atoms=HostRegularDensity.density n host E.H (E.α/n) (E.β/n) X Y from (regular_atom_product E r hd u reg).symm]
    dsimp only [HostProbe.leading,HostRegularDensity.density]
    rw [lex,ley,ei,eq,show k=X.length+Y.length from rfl,pow_add,div_pow,div_pow];field_simp
  let V:=vacancyMass E I Q A
  have pos : 0<(n:ℝ)^k:=pow_pos (by exact_mod_cast E.positive) _
  change |(n:ℝ)^k*(V:ℝ)-((HostProbe.leading n host E.H E.α E.β I Q*ref:ℚ):ℝ)|≤_ at h
  rw [←normalized,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_assoc,←mul_sub,abs_mul,abs_of_pos pos] at h
  apply (le_div_iff₀ pos).mpr
  rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,mul_comm]
  exact h

/-- Summation of the signed regular entries. The active axes may depend
on every individual expanded line configuration. -/
theorem signed_vacancy_entries {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host)
    (r : ι→Demand n host) (F : Finset (∀i,Entry (r i))) (A : (∀i,Entry (r i))→Finset Axis)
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
end NoFourCircle.HostFrozenLine
