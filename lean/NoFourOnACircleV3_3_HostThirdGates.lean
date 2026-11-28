import NoFourOnACircleV3_3_HostThirdReferenceMass
import NoFourOnACircleV3_3_HostGatedRecords

/-! # Identifying the host reference vacancy product with the third-layer model -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.LocalProbeLoss
open ThirdLayer.PopulationTransfer FirstSource FirstDirections FirstLineGraph
open RootTestGeometry RootTestVariance HostTransfer HostKernel HostRegularDensity
open JointPattern.Grid PaperScale PaperPattern RowConditional TwoColourPopulation
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem physical_base (D : Data) (a : Axis) :
    HostProbe.physicalBase D.n D.host a=
      reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) a := by
  ext g
  constructor
  · intro hg
    obtain ⟨base,h1,h2⟩ := Finset.mem_filter.mp hg
    obtain ⟨p,q,rest⟩ := (mem_pairs ..).mp base
    exact (mem_pairs ..).mpr ⟨List.mem_toFinset.mpr ((mem_sites D _).mpr ⟨grid_point p,h1⟩),
      List.mem_toFinset.mpr ((mem_sites D _).mpr ⟨grid_point q,h2⟩),rest⟩
  · intro hg
    have base := reflected_subset D a hg
    have pts := (mem_pairs ..).mp hg
    exact Finset.mem_filter.mpr ⟨base,
      ((mem_sites D _).mp (List.mem_toFinset.mp pts.1)).2,
      ((mem_sites D _).mp (List.mem_toFinset.mp pts.2.1)).2⟩

theorem pair_kernel_own (D : Data) (rp : 1≤R D.n) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (g : Chord) (hg : g∈reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)) :
    D.pairKernel g.1 g.2=HostAxisClipping.own D.n D.host D.H (point (direction (R D.n) i))
      (point g.2,point g.1) := by
  have pts := (mem_pairs ..).mp hg
  have p := (mem_sites D _).mp (List.mem_toFinset.mp pts.1)
  have q := (mem_sites D _).mp (List.mem_toFinset.mp pts.2.1)
  have pair := (MomentVacancy.pair_character i s _ _ p.1 q.1).mpr
    ⟨fun eq=>pts.2.2.1 (point_inj eq.symm),pts.2.2.2.2⟩
  have legal := singletons_compatible (r:=R D.n) _ _ p.1 q.1
    (fun eq=>pts.2.2.1 (point_inj eq))
  have col := HostRegularDensity.single_column_grid D.n D.host D.H (SecondGeometry.directions (R D.n))
    [point g.1] (point g.2) (fun e=>List.mem_toFinset.mpr (dirs_special rp e))
    (by simpa using legal.2.1)
  have own := HostProbe.singleton_kernel D.host rp i s D.H pair
  rw [col] at own
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton] at own
  rw [host_pair_kernel D g.1 g.2 p.1]
  exact own

theorem chord_sum_occupancy (D : Data) (rp : 1≤R D.n) (i : SecondGraph.Dir (R D.n)) (s : ℤ) :
    (∑g∈HostProbe.physicalBase D.n D.host (commonAxis i s),
      HostProbe.chordWeight D.n D.host D.H D.α D.β (fun _=>point (direction (R D.n) i)) (commonAxis i s) g)=
      D.occupancy (commonAxis i s) := by
  rw [physical_base]
  apply Finset.sum_congr rfl
  intro g hg
  rw [HostProbe.chordWeight,←pair_kernel_own D rp i s g hg]
  ring

theorem reference_vacancies {c n host} (E : HostPopulation.Construction c n host)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (A : Finset Axis)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a)) :
    HostFrozenLine.refVacancies E (fun a=>point (direction (R n) (slot a))) A=
      ∏a∈A,(1-(modelData E).occupancy a) := by
  apply Finset.prod_congr rfl
  intro a ha
  congr 1
  have eq := chord_sum_occupancy (modelData E) E.window.positiveR (slot a) (off a)
  rw [←axes a ha] at eq
  exact eq

theorem reference_vacancies_bounds {c n host} (E : HostPopulation.Construction c n host)
    (aa : 0≤E.α) (bb : 0≤E.β) (trial : ∀a,(modelData E).occupancy a≤1)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (A : Finset Axis)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a)) :
    0≤HostFrozenLine.refVacancies E (fun a=>point (direction (R n) (slot a))) A ∧
      |HostFrozenLine.refVacancies E (fun a=>point (direction (R n) (slot a))) A|≤1 := by
  rw [reference_vacancies E slot off A axes]
  have non a : 0≤1-(modelData E).occupancy a := sub_nonneg.mpr (trial a)
  have cap a : 1-(modelData E).occupancy a≤1 :=
    sub_le_self _ (occupancy_nonnegative (modelData E) E.width aa bb a)
  have p := Finset.prod_nonneg (fun a (_:a∈A)=>non a)
  refine ⟨p,?_⟩
  rw [abs_of_nonneg p]
  exact Finset.prod_le_one (fun a _=>non a) (fun a _=>cap a)

end
end NoFourCircle.HostThird
