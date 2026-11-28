import NoFourOnACircleV3_2_SignedBridge
import NoFourOnACircleV3_2_Construction

/-! # The actual Section 3 law in the fixed-order expansions of Section 5 -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open TwoColourPopulation FirstLineGraph FirstSource PaperScale FixedOrder PaperPattern
open RootTestVariance RootTestGeometry RowConditional
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def asExperiment {c n} (E : Construction c n) : Experiment n :=
  ⟨E.window,E.positive,E.prior,E.H,E.σ,E.width,E.minDegree,E.maxDegree⟩

theorem physical_leading {c n} (E : Construction c n) (law : PatternLaw E)
    (I Q : Finset ThirdLayer.Site) {k : ℕ} (small : I.card+Q.card≤k) (cap : k≤R n) :
    ((|SharedProbe.prob (asExperiment E).atoms (asExperiment E).law.mass (asExperiment E).first
      (asExperiment E).second I Q-leading n E.α E.β E.H I Q|:ℚ):ℝ) ≤
      envelope n E.H k/(n:ℝ)^(I.card+Q.card) := by
  let t:=I.card+Q.card
  let A:=I.toList.map point
  let B:=Q.toList.map point
  have obs : SharedProbe.prob (asExperiment E).atoms (asExperiment E).law.mass (asExperiment E).first
      (asExperiment E).second I Q=E.prob A B := physical_average (asExperiment E) I Q
  have ia : A.length=I.card := by simp [A]
  have qb : B.length=Q.card := by simp [B]
  have setA : A.toFinset=I.image point := by ext x;simp [A]
  have setB : B.toFinset=Q.image point := by ext x;simp [B]
  have z:=law A B (I.nodup_toList.map point_inj) (Q.nodup_toList.map point_inj) (by rw [ia,qb];exact small.trans cap)
  rw [setA,setB] at z
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have pos:=pow_pos np t
  have non : 0≤envelope n E.H k := mul_nonneg (Real.rpow_nonneg np.le _) (Real.exp_pos _).le
  rw [obs]
  by_cases good : QueryCompatible n I Q
  · have pg : PaperCompatible n (R n) (I.image point) (Q.image point) := good
    rw [if_pos pg,ia,qb] at z
    rw [leading,if_pos good]
    let K:=kernels n E.H A B
    let ρ:=E.prob A B
    have eq : (n:ℚ)^t*(ρ-(E.α/n)^I.card*(E.β/n)^Q.card*K)=
        (n:ℚ)^t*ρ-E.α^I.card*E.β^Q.card*K := by
      dsimp only [t]
      have p : (n:ℚ)≠0 := by exact_mod_cast np.ne'
      rw [mul_sub,pow_add,div_pow,div_pow];field_simp
    change ((|(n:ℚ)^t*ρ-E.α^I.card*E.β^Q.card*K|:ℚ):ℝ)≤envelope n E.H t at z
    rw [←eq,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at z
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact z.trans (envelope_mono n (by exact_mod_cast E.width) small)
  · have pg : ¬PaperCompatible n (R n) (I.image point) (Q.image point) := good
    rw [if_neg pg] at z
    rw [leading,if_neg good,z,sub_self,abs_zero,Rat.cast_zero]
    exact div_nonneg non pos.le

end
end NoFourCircle.ThirdLayer.PopulationTransfer
