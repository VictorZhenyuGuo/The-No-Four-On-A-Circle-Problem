import NoFourOnACircleV3_2_ResourceExcess

/-! # The expected total raw mass on the square and unnormalized excess -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable

theorem raw_mass_lower {c n} (E : Construction c n) (cmp : physicalComparison E) :
    let X:=asExperiment E;let m:=model E
    (∑p∈grid n,m.reference p .free)-(n:ℚ)^2*tolerance E≤
      ∑o∈X.atoms,X.law.mass o*∑p∈grid n,m.actual (X.first o) (X.second o) p:=by
  intro X m
  have le (p) (hp : p∈grid n) : m.reference p .free-tolerance E≤
      ∑o∈X.atoms,X.law.mass o*m.actual (X.first o) (X.second o) p:=by
    have h:=(cmp.1 p (Finset.mem_toList.mpr hp)).1
    dsimp only at h;rw [total_atoms] at h;linarith only [h]
  simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
  apply le_trans _ (Finset.sum_le_sum le)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have en : 0≤tolerance E:=div_nonneg zero_le_one (pow_nonneg (by linarith only [E.width]) _)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast grid_card n) en) _

theorem total_excess_rescale {Ω : Type} (A : Finset Ω) (mass Z : Ω→ℚ) (n : ℕ) (hn : 0<n) (θ : ℚ) :
    (∑o∈A,mass o*excess (Z o) ((n:ℚ)*θ))=(n:ℚ)*total A.toList (fun o=>mass o*excess (Z o/n) θ):=by
  rw [total_atoms,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro o _
  rw [excess_rescale n hn];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
