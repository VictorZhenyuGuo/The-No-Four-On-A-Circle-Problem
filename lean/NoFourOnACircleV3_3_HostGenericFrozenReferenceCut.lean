import NoFourOnACircleV3_3_HostFrozenRegular
import NoFourOnACircleV3_3_HostPairReference
import NoFourOnACircleV3_3_HostReferenceError
import NoFourOnACircleV3_3_HostGenericWindow
import NoFourOnACircleV3_3_HostFrozenReferenceCut

/-! # The two frozen-root reference tails on their exact record scale -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry
noncomputable section
set_option exponentiation.threshold 12000
set_option maxRecDepth 10000

theorem frozen_reference_tails {c n host} (E : HostPopulation.Construction c n host)
    (k : ℕ) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (w : Window E)
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (x : Site)
    (F : LineRecords.Record Site) (p q : Site)
    (hp : p∈(HostTransfer.modelData E).sites) (hq : q∈(HostTransfer.modelData E).sites) :
    let J:=jointSlots E p q b b
    let B:=HostMergedRootLines.frozenRootPart E b x F p q
    let t:=E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F
    |formalRootTerm E b x F p q-B*Bonferroni.alternate J k|≤t ∧
    |B*Bonferroni.elementary J k|≤t := by
  intro J B t
  have h0 : 0≤E.H := by linarith only [E.width]
  have cap (z : Site) (hz : z∈(HostTransfer.modelData E).sites) :
      |retainedReference (HostTransfer.modelData E).model z (.fixed b F) b|≤referenceCap E.H :=
    HostThird.filtered_reference_cap (HostTransfer.modelData E) lw z hz _ _ List.filter_sublist
  have weight : |B|≤E.H*(referenceCap E.H)^2/(n:ℚ)^recordSize F := by
    dsimp only [B,HostMergedRootLines.frozenRootPart]
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (show (0:ℚ)≤(n:ℚ)^recordSize F by positivity)]
    have prod:=mul_le_mul (cap p hp) (cap q hq) (abs_nonneg _) ((abs_nonneg _).trans (cap p hp))
    have dens:=div_le_div_of_nonneg_right (density_cap E w.first w.second b hb x F)
      (show (0:ℚ)≤(n:ℚ)^recordSize F by positivity)
    exact (mul_le_mul dens prod (by positivity) (by positivity)).trans_eq (by ring)
  have valid (z : ℚ) (hz : z∈J) : 0≤z ∧ z≤1 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (List.mem_append.mp hu).elim
      (HostThird.valid_slot (HostTransfer.modelData E) lw p hp b u)
      (HostThird.valid_slot (HostTransfer.modelData E) lw q hq b u)
  have fac : ∀j,Bonferroni.factorial j=j.factorial := by
    intro j
    induction j with
    | zero=>rfl
    | succ j ih=>simp only [Bonferroni.factorial,ih,Nat.factorial_succ,Nat.mul_comm]
  have elem:=HostThird.square_ordinary_factorial (HostTransfer.modelData E) lw p q hp hq b b k
  dsimp only at elem
  rw [fac,mul_comm (k.factorial:ℚ)] at elem
  have upper : Bonferroni.elementary J k≤(256:ℚ)^k/k.factorial :=
    (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr elem
  have rem:=Bonferroni.independent_remainder J valid k
  have nonneg : 0≤Bonferroni.elementary J k := (abs_nonneg _).trans rem
  have budget (v : ℚ) (hv : |v|≤(256:ℚ)^k/k.factorial) : |B*v|≤t := by
    rw [abs_mul]
    exact (mul_le_mul weight hv (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [t];ring)
  refine ⟨?_,budget _ ((abs_of_nonneg nonneg).le.trans upper)⟩
  · rw [frozen_reference_product E lw b x F p q hp hq,←mul_sub]
    exact budget _ (rem.trans upper)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
