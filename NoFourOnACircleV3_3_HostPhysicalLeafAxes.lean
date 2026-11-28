import NoFourOnACircleV3_3_HostRootTableWeights
import NoFourOnACircleV3_3_HostOrdinaryTableGates
import NoFourOnACircleV3_2_PhysicalLeafAxes

/-! # Every queried vacancy at a fixed-order leaf is a physical heavy bisector -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev physicalAxis := MergedRootLines.physicalAxis

def recordSites (r : LineRecords.Record Site) := (unpackRecord r).1.toList++(unpackRecord r).2.toList

theorem read_mark {c n host} (_E : HostPopulation.Construction c n host) {p q U V} (F : @Table (R n) n host p q U V) (x : Site) (i : Index (R n)) :
    ∀u∈recordSites (readLine F x i),u∈grid n ∧ aligned (direction (R n) i) x u=true := by
  by_cases h:key x i∈merged p q U V
  · let k : Slots p q U V:=⟨key x i,h⟩
    let d:=direction (R n) i
    let v:=pivot p q U (key x i)
    have offset:=congrArg Prod.snd (canonical_key p q U V _ h)
    change intercept d v=intercept d x at offset
    have site (u : carrier n host p q U (key x i)) : loc u.val∈grid n ∧ aligned d x (loc u.val)=true := by
      have info := (HostKernel.mem_line n host (point d) (point v) u.val).mp (List.mem_toFinset.mp u.property)
      have board : loc u.val∈grid n := HostTransfer.loc_in_grid u.val info.1
      have along : aligned d v (loc u.val)=true := decide_eq_true info.2.1
      exact ⟨board,(intercept_iff ..).mp (offset.symm.trans ((intercept_iff ..).mpr along))⟩
    dsimp only [d] at site
    rw [readLine,dif_pos h]
    change ∀u∈recordSites (siteRecord (F k)),_
    cases e₁:(F k).1 <;> cases e₂:(F k).2 <;> simp [siteRecord,e₁,e₂,recordSites,unpackRecord,site]
  · rw [readLine,dif_neg h];simp [recordSites,unpackRecord]

private theorem mark_axis {c n host} (E : HostPopulation.Construction c n host) {p q U V} (F : @Table (R n) n host p q U V) (x : Site) (xg : x∈grid n)
    (i : Index (R n)) (u : Site) (inR : u∈recordSites (readLine F x i)) (ne : u≠x) : physicalAxis n (ProbeGraph.axisOf x u) := by
  obtain ⟨gg,al⟩:=read_mark E F x i u inR
  obtain ⟨k,z,_,ax⟩:=axis_along _ x u (List.get_mem ..) xg gg ne.symm al
  exact ⟨k,z,ax⟩

theorem base_physical {c n host} (E : HostPopulation.Construction c n host) {p q U V} (F : @Table (R n) n host p q U V) (x : Site) (xg : x∈grid n)
    (D : List (Index (R n))) : ∀a∈tableAxes F x D,physicalAxis n a := by
  intro a ha;obtain ⟨i,_,h⟩:=List.mem_flatMap.mp ha
  obtain ⟨u,um,rfl⟩:=List.mem_map.mp h
  obtain ⟨hu,ne⟩:=List.mem_filter.mp um
  exact mark_axis E F x xg i u hu (of_decide_eq_true ne)

theorem selected_physical {c n host} (E : HostPopulation.Construction c n host) {p q U V} (F : @Table (R n) n host p q U V) (s : Selector (R n)) (xg : s.root∈grid n) :
    ∀a∈selectedAxes F s,physicalAxis n a := by
  intro a ha;obtain ⟨u,um,rfl⟩:=List.mem_map.mp ha
  obtain ⟨hu,ne⟩:=List.mem_filter.mp um
  apply mark_axis E F s.root xg s.i u _ (of_decide_eq_true ne)
  apply List.mem_append.mpr
  cases eq:s.label <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] at hu
  · exact Or.inl hu
  · exact Or.inr hu

def leaves {r n host p q U V} (F : @Table r n host p q U V) : List (Selector r)→List Axis→Finset (Finset Axis)
  | [],A=>{A.toFinset}
  | s::T,A=>leaves F T A∪leaves F T (A++selectedAxes F s)

theorem leaf_resources {c n host} (E : HostPopulation.Construction c n host) {p q U V} (F : @Table (R n) n host p q U V) (T : List (Selector (R n)))
    (on : ∀s∈T,s.root∈grid n) (A : List Axis) (base : ∀a∈A,physicalAxis n a) :
    ∀C∈leaves F T A,C.card≤A.length+T.length ∧ ∀a∈C,physicalAxis n a := by
  induction T generalizing A with
  | nil => intro C h;obtain rfl:=Finset.mem_singleton.mp h;exact ⟨by simpa using List.toFinset_card_le A,fun _ ha=>base _ (List.mem_toFinset.mp ha)⟩
  | cons s T ih =>
    intro C h
    have o:=fun z hz=>on z (List.mem_cons_of_mem s hz)
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨sz,ok⟩:=ih o A base C h;exact ⟨by simp only [List.length_cons];omega,ok⟩
    · obtain ⟨sz,ok⟩:=ih o _ (fun a ha=>(List.mem_append.mp ha).elim (base a) (selected_physical E F s (on s List.mem_cons_self) a)) C h
      rw [List.length_append] at sz
      have c:=selected_length F s
      exact ⟨by simp only [List.length_cons];omega,ok⟩

/-- Error propagation visits only the genuine axis choices, and retains
all duplicate leaves with their original signs. -/
theorem leaf_stability {r n host p q U V} (F : @Table r n host p q U V) (T : List (Selector r)) (A : List Axis)
    (f g : Finset Axis→ℚ) (B : ℚ) (bound : ∀C∈leaves F T A,|f C-g C|≤B) :
    |signedLeaves F f T A-signedLeaves F g T A|≤2^T.length*B := by
  induction T generalizing A with
  | nil => exact (bound _ (Finset.mem_singleton_self _)).trans (by simp)
  | cons s T ih =>
    have h₁:=ih A (fun C h=>bound C (Finset.mem_union_left _ h))
    have h₂:=ih (A++selectedAxes F s) (fun C h=>bound C (Finset.mem_union_right _ h))
    simp only [signedLeaves,List.length_cons,pow_succ]
    rw [show ∀a b c d:ℚ,a-b-(c-d)=(a-c)+(-(b-d)) by intros;ring]
    refine (abs_add_le ..).trans ?_;rw [abs_neg];linarith

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
