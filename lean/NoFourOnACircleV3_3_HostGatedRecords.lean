import NoFourOnACircleV3_3_HostVacantRecordEntries
import NoFourOnACircleV3_3_HostRecordComparison

/-! # Signed line-record expansions with the complete family of queried vacancies -/
namespace NoFourCircle.HostFrozenLine
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale HostRegularDensity HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open SecondGraph RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

def recordVacancy {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (A : Finset Axis) : ℚ :=
  ∑j∈(HostTransfer.atoms E),(E.population.mass j*(∏a∈A,vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a))*
    ∏i,if (r i).first=(HostFrozenLine.observed E (r i).d (r i).p j).1 ∧
      (r i).second=(HostFrozenLine.observed E (r i).d (r i).p j).2 then 1 else 0

def referenceEntry {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  ∏i,atom E.α E.β E.H (u i).1 (u i).2

private theorem actual_mask {c n host} (E : HostPopulation.Construction c n host) (X Y : List GridPoint) (j : E.population.Ω) :
    occurs X (E.population.outcome j).1*occurs Y (E.population.outcome j).2=
      markMask E (X.map loc) (Y.map loc) j := by
  have char (X o : List GridPoint) : occurs X o=if (X.map loc).toFinset⊆(o.map loc).toFinset then 1 else 0 := by
    have h:=occurs_list (X.map loc) o
    rwa [List.map_map,show point ∘ loc=id from rfl,List.map_id] at h
  rw [char,char]
  unfold HostProbe.markMask
  change (if (X.map loc).toFinset⊆(HostTransfer.first E j).toFinset then (1:ℚ) else 0)*(if (Y.map loc).toFinset⊆(HostTransfer.second E j).toFinset then 1 else 0)=
    if (X.map loc).toFinset⊆(HostTransfer.first E j).toFinset ∧ (Y.map loc).toFinset⊆(HostTransfer.second E j).toFinset then 1 else 0
  split_ifs <;> simp_all

/-- Carries through all absent-record signs while the very same actual
vacancy gates are held fixed. -/
theorem physical_gated_expansion {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (A : Finset Axis) :
    recordVacancy E r A=∑u : ∀i,Entry (r i),coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A := by
  unfold recordVacancy
  simp_rw [record_atom_expansion E r hd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  unfold HostProbe.vacancyMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_mask]
  dsimp only [coefficient,oldMarks,newMarks]
  ring

theorem formal_gated_expansion {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (A : Finset Axis) (normal : Axis→GridPoint) :
    (∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A=
      ∑u : ∀i,Entry (r i),coefficient r u*referenceEntry E r u*refVacancies E normal A := by
  rw [independent_product r E.α E.β E.H E.width,Finset.sum_mul]
  rfl

/-- Keeps the two signed exceptional remainders separate, allowing
bounds derived before taking absolute values on the irregular branches. -/
theorem gated_record_bound {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (A : Finset Axis) (normal : Axis→GridPoint) (F : Finset (∀i,Entry (r i)))
    (entry : ∀u∈F,((|vacancyMass E (oldMarks r u) (newMarks r u) A-referenceEntry E r u*refVacancies E normal A|:ℚ):ℝ)≤entryError E r u A) :
    let active:=fun u=>coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A
    let formal:=fun u=>coefficient r u*referenceEntry E r u*refVacancies E normal A
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      (∑u∈F,(|coefficient r u|:ℚ)*entryError E r u A)+
      ((|∑u∈Finset.univ\F,active u|:ℚ):ℝ)+((|∑u∈Finset.univ\F,formal u|:ℚ):ℝ) := by
  intro active formal
  rw [physical_gated_expansion E r hd A,formal_gated_expansion]
  have core:=signed_vacancy_entries E r F (fun _=>A) (fun _=>normal) entry
  change ((|(∑u∈F,active u)-∑u∈F,formal u|:ℚ):ℝ)≤_ at core
  change ((|(∑u,active u)-∑u,formal u|:ℚ):ℝ)≤_
  have sum (f : (∀i,Entry (r i))→ℚ) : (∑u,f u)=(∑u∈F,f u)+∑u∈Finset.univ\F,f u := (Finset.sum_add_sum_compl F f).symm
  rw [sum active,sum formal,show (∑u∈F,active u)+(∑u∈Finset.univ\F,active u)-((∑u∈F,formal u)+∑u∈Finset.univ\F,formal u)=
      ((∑u∈F,active u)-(∑u∈F,formal u))+(∑u∈Finset.univ\F,active u)-(∑u∈Finset.univ\F,formal u) by ring]
  apply le_trans ((Rat.cast_le (K:=ℝ)).mpr (abs_sub _ _))
  push_cast
  have t:=(Rat.cast_le (K:=ℝ)).mpr (abs_add_le ((∑u∈F,active u)-(∑u∈F,formal u)) (∑u∈Finset.univ\F,active u))
  push_cast at t core
  simp only [coefficient,Rat.cast_prod] at *
  linarith only [t,core]

end
end NoFourCircle.HostFrozenLine
