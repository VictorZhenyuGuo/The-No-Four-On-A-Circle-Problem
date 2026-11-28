import NoFourOnACircleV3_2_PairCutoffBudget
import NoFourOnACircleV3_2_PhysicalMergedTable

/-! # The complete second moment on every represented axis -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192

theorem reflection_support {c n} (E : Construction c n) (i : Index (R n)) (z : ℤ) :
    reflectedSupport E (commonAxis i z)=reflectedPairs (grid n) (aligned (direction (R n) i)) (commonAxis i z):=by
  let b:=direction (R n) i
  ext e
  constructor
  · intro h
    unfold reflectedSupport at h
    rw [heavy_eq (model E) rfl] at h
    obtain ⟨p,q,ne,_,axis⟩:=(mem_pairs ..).mp h
    exact (mem_pairs ..).mpr ⟨p,q,ne,(reflecting_alignment i z e h).2,axis⟩
  · intro h
    obtain ⟨p,q,ne,al,axis⟩:=(mem_pairs ..).mp h
    exact (mem_pairs ..).mpr ⟨p,q,ne,List.any_eq_true.mpr ⟨b,List.get_mem _ _,al⟩,axis⟩

def regularDomain (ds : Finset Direction) (A : Finset Chord) :=
  (A×ˢA).filter (fun z=>z.2≠z.1 ∧ ¬Exceptional ds z.1 z.2)

theorem retained_domain (ds : Finset Direction) (A : Finset Chord) (f : Chord→Chord→ℚ) :
    retained ds A f=∑z∈regularDomain ds A,f z.1 z.2:=by
  simp only [retained,regularDomain,Finset.sum_filter,Finset.sum_product]

theorem eventual_omissions {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀E : Construction c n,
    (100:ℝ)≤E.H → 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ):=by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(999/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10
  filter_upwards [width_range (mul_pos (by norm_num : (0:ℝ)<2621) cp),grow] with n wid large
  intro E hh
  let G:=realWidth c n
  have n0 : (0:ℝ)<n:=by exact_mod_cast E.positive
  have g0 : 0<G:=by have h:=hh.trans E.bandwidth.2;dsimp [G];linarith only [h]
  have all : G^2621≤(n:ℝ)^(1/1000:ℝ):=by
    apply le_trans _ wid.2
    change (Real.exp (c*_))^2621≤Real.exp ((2621*c)*_)
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    apply le_of_eq
    ring
  have price:=(mul_le_mul large all (pow_nonneg g0.le 2621) (Real.rpow_nonneg n0.le _))
  change 10*G^2621≤(n:ℝ)^(999/1000:ℝ)*(n:ℝ)^(1/1000:ℝ) at price
  rw [←Real.rpow_add n0] at price
  norm_num at price
  rw [show (-21:ℝ)=-(21:ℕ) by norm_num,Real.rpow_neg g0.le,Real.rpow_natCast]
  apply (div_le_iff₀ n0).mpr
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (pow_pos g0 21)).mpr
  calc
    10*(E.H:ℝ)^2600*G^21≤10*G^2600*G^21:=by gcongr;exact E.bandwidth.2
    _ = 10*G^2621:=by rw [mul_assoc,←pow_add]
    _ ≤ _:=price

end
end NoFourCircle.ThirdLayer.MergedRootLines
