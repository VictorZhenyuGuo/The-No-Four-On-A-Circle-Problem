import NoFourOnACircleV3_3_HostGenericWindow
import NoFourOnACircleV3_3_HostModelComparison
import NoFourOnACircleV3_3_HostThirdRaw

/-! # Full-square semantics and one actual source for every cutoff

The host construction on the complete square has density one and density
prefactor one half. Thus its actual weights agree with the normalized
Model weights used in the generic moment-transfer lemmas.
-/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open Filter FirstSource FirstDirections PaperScale SquareReference PopulationTransfer TwoColourPopulation
open HostMergedRootLines BandwidthImplementation RootTestGeometry RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

def squareHost (n : ℕ) : Finset GridPoint := (squarePoints n).toFinset

theorem square_allowed (n : ℕ) : HostAxisMass.allowed n (squareHost n)=squarePoints n := by
  unfold HostAxisMass.allowed
  apply List.filter_eq_self.mpr
  intro p hp
  simpa only [squareHost,List.mem_toFinset,decide_eq_true_eq] using hp

theorem square_density {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (HostTransfer.modelData E).density=1 := by
  change ((HostAxisMass.allowed n (squareHost n)).length:ℚ)/(n:ℚ)^2=1
  rw [square_allowed]
  have len : (squarePoints n).length=n*n:=length_rectanglePoints n n
  rw [len]
  push_cast
  have nn : (n:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt E.positive
  field_simp

theorem square_prefactor {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (HostTransfer.modelData E).prefactor=1/2 := by
  rw [HostThird.Data.prefactor,square_density]
  norm_num [densePrefactor]

theorem square_actual {c n} (E : HostPopulation.Construction c n (squareHost n))
    (S T : List Site) (p : Site) :
    (HostTransfer.modelData E).actual S T p=(HostTransfer.modelData E).model.actual S T p := by
  rw [HostThird.actual_scaled,square_prefactor]
  ring

theorem square_reference {c n} (E : HostPopulation.Construction c n (squareHost n))
    (p : Site) (policy : Policy) :
    (HostTransfer.modelData E).reference p policy=(HostTransfer.modelData E).model.reference p policy := by
  rw [HostThird.Data.reference,square_prefactor]
  ring

theorem square_raw {c n} (E : HostPopulation.Construction c n (squareHost n))
    (S T : List Site) (p : Site) :
    (HostTransfer.modelData E).raw S T p=(HostTransfer.modelData E).model.raw S T p := by
  rw [HostThird.Data.raw,square_prefactor]
  ring

theorem square_sites {c n} (E : HostPopulation.Construction c n (squareHost n)) (p : Site) :
    p∈(HostTransfer.modelData E).sites ↔ p∈TwoAxisRoots.grid n := by
  constructor
  · exact HostThird.site_grid _
  · intro hp
    apply (HostThird.mem_sites _ _).mpr
    exact ⟨grid_point hp, List.mem_toFinset.mpr (grid_point hp)⟩

/-- The same physically constructed E is available before any cutoff k is
chosen. Its bandwidth follows the paper's permitted exponential branch. -/
theorem square_source : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : HostPopulation.Construction c n (squareHost n),
      HostThird.NearUnit E ∧ Window E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
      HostThird.LoadWindow (HostTransfer.modelData E) := by
  obtain ⟨c,cp,common⟩:=paper_host_moment_source
  refine ⟨c,cp,?_⟩
  filter_upwards [common,eventually_ge_atTop (1:ℕ)] with n source positive
  have len : 0<(HostAxisMass.allowed n (squareHost n)).length := by
    rw [square_allowed,show (squarePoints n).length=n*n from length_rectanglePoints n n]
    exact Nat.mul_pos positive positive
  obtain ⟨E,near,w,law,mu,_,load,_,_,_⟩:=source (squareHost n) len
  exact ⟨E,near,Window.ofPaper w,law,mu,load⟩

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
