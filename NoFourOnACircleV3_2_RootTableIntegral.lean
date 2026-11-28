import NoFourOnACircleV3_2_PhysicalMergedTable
import NoFourOnACircleV3_2_GatedRecords

/-! # Exact gated expectation over complete line-table assignments -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Table {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) :=
  (k : Slots p q U V)→Option (carrier n p q U k.val)×Option (carrier n p q U k.val)

theorem entry_gate {κ : Type*} [Fintype κ] {L : κ→Type*} [∀i,DecidableEq (L i)] (F G : (k : κ)→Option (L k)×Option (L k)) :
    (∏k,if (F k).1=(G k).1 ∧ (F k).2=(G k).2 then (1:ℚ) else 0)=if F=G then (1:ℚ) else 0 := by
  by_cases eq : F=G
  · subst G;simp
  · rw [if_neg eq]
    have ne : ∃k,F k≠G k:=by by_contra! same;exact eq (funext same)
    obtain ⟨k,diff⟩:=ne
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg (fun h=>diff (Prod.ext h.1 h.2)))

/-- The axes may depend on every complete record in the assignment;
independence of labels or of root statistics is never assumed here.
This exact disintegration supplies the concrete entrance into the signed
frozen-record estimate for both roots. -/
theorem table_expectation {c n} (E : Construction c n) (p q : Site) (U V : Finset (Index (R n)))
    (weight : Table n p q U V→ℚ) (axes : Table n p q U V→Finset Axis) :
    let M:=asExperiment E
    let actual:=physicalTable E p q U V
    (∑j∈M.atoms,(M.law.mass j*weight (actual j))*∏a∈axes (actual j),vacancy (heavyB (R n)) (M.first j) (M.second j) a) =
      ∑F : Table n p q U V,weight F*recordVacancy E (demands n p q U V F) (axes F) := by
  intro M actual
  let v (j : M.law.Ω) (F : Table n p q U V):=∏a∈axes F,vacancy (heavyB (R n)) (M.first j) (M.second j) a
  have expand (F : Table n p q U V) :
      recordVacancy E (demands n p q U V F) (axes F)=∑j∈M.atoms,(M.law.mass j*v j F)*(if F=actual j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    change (M.law.mass j*v j F)*(∏k,if (F k).1=(actual j k).1 ∧ (F k).2=(actual j k).2 then (1:ℚ) else 0)=_
    exact congrArg (fun z=>(M.law.mass j*v j F)*z) (entry_gate F (actual j))
  simp_rw [expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (actual j)]
  · simp [v];ring
  · intro F _ diff;rw [if_neg diff,mul_zero,mul_zero]
  · exact fun h=>(h (Finset.mem_univ _)).elim

/-- A point on a selected geometric line is represented in its canonical
dependent finite carrier. This also admits the root itself. -/
def markAt {r n} (p q x : Site) (U V : Finset (Index r)) (i : Index r) (hk : key x i∈merged p q U V)
    (u : Site) (ug : u∈grid n) (along : aligned (direction r i) x u=true) : carrier n p q U (key x i) :=
  ⟨point u,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨grid_point ug,by
    have same:=congrArg Prod.snd (canonical_key p q U V _ hk)
    change intercept (direction r i) (pivot p q U (key x i))=intercept (direction r i) x at same
    exact (intercept_iff ..).mp (same.trans ((intercept_iff ..).mpr along))⟩)⟩

def hasLabel {β : Type*} (second : Bool) (entry : Option β×Option β) (x : β) :=
  if second then entry.2=some x else entry.1=some x

/-- Fixing the first or second label of a forced partner is an ordinary
constraint on the physical table, not a new probability input. -/
theorem compulsory_label {c n} (E : Construction c n) (p q x : Site) (U V : Finset (Index (R n))) (i : Index (R n))
    (hk : key x i∈merged p q U V) (u : Site) (ug : u∈grid n) (along : aligned (direction (R n) i) x u=true)
    (second : Bool) (j : E.population.Ω) :
    hasLabel second (physicalTable E p q U V j ⟨key x i,hk⟩) (markAt p q x U V i hk u ug along) ↔
      u∈if second then (asExperiment E).second j else (asExperiment E).first j := by
  let y:=markAt p q x U V i hk u ug along
  have h:=FrozenLine.observed_hits E (point (direction (R n) i)) (point (pivot p q U (key x i)))
    (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩) j y
  have mem (S : List GridPoint) : point u∈S ↔ u∈S.map loc := by
    constructor
    · intro inS;exact List.mem_map.mpr ⟨point u,inS,rfl⟩
    · rintro hi;obtain ⟨w,hw,eq⟩:=List.mem_map.mp hi; exact congrArg point eq ▸hw
  cases second
  · exact h.1.trans (mem _)
  · exact h.2.trans (mem _)

end
end NoFourCircle.ThirdLayer.MergedRootLines
