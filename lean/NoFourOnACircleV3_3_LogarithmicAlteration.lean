import NoFourOnACircleV3_3_LogarithmicThreeLayer
import NoFourOnACircleV3_3_HostLeadingTerm
import NoFourOnACircleV3_2_PaperStatements

/-! The host and square bounds obtained from the actual logarithmic sampler. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter PaperScale BandwidthImplementation HostTheorem
noncomputable section
open scoped Topology

def logarithmicLoss : ℚ := 30001+HostDeletion.deleteCap

theorem logarithmicLoss_nonnegative : 0≤logarithmicLoss := by
  unfold logarithmicLoss
  linarith only [HostDeletion.scalar_caps.2.2]

theorem ThreeLayerSample.rank_size {c n host} (S : ThreeLayerSample c n host) :
    (let ρ:=(HostTransfer.modelData S.source).density;
      min (3*ρ) (1+3*ρ/2)*(n:ℚ)-30000*(n:ℚ)/(R n:ℚ)≤
        (HostDeletion.actualUnion S.source S.load S.degrees).average (fun Z=>(Z.card:ℚ))) := by
  have rp : (0:ℚ)<R n := by exact_mod_cast S.source.window.positiveR
  have rh : (R n:ℚ)≤S.source.H := by exact_mod_cast S.source.bandwidth.1
  have price:=div_le_div_of_nonneg_left (show (0:ℚ)≤30000*n by positivity) rp rh
  exact (sub_le_sub_left price _).trans S.size

/-- The lower bound follows from this very sample's expected size and actual
obstruction count, using the already defined finite alteration. -/
theorem ThreeLayerSample.host_bound {c n} {B : List GridPoint}
    (S : ThreeLayerSample c n B.toFinset) (sub : B.Sublist (squarePoints n)) :
    (denseNumerator n B.length:ℚ)/(2*n)-logarithmicLoss*n/(R n:ℚ)≤hostMaximum B := by
  have size:=S.rank_size
  have id:=(HostThird.prefactor_and_mass (HostTransfer.modelData S.source)
    S.load.density (HostThird.density_bounds _).2).2.2
  dsimp only at size
  rw [←id,←dense_leading_term B sub S.source S.load.density] at size
  have score:=HostDeletion.actual_host_score S.source S.load S.degrees B sub rfl
  calc
    _=((denseNumerator n B.length:ℚ)/(2*n)-30000*n/(R n:ℚ))-
        (HostDeletion.deleteCap+1)*n/(R n:ℚ) := by unfold logarithmicLoss;ring
    _≤_ := (sub_le_sub size S.deletion).trans score

theorem logarithmic_host_rank_rate : ∀ᶠ n : ℕ in atTop,
    ∀B : List GridPoint,B.Sublist (squarePoints n) →
      (denseNumerator n B.length:ℝ)/(2*n)-(logarithmicLoss:ℝ)*n/(R n:ℝ)≤hostMaximum B := by
  filter_upwards [logarithmic_three_layer] with n give
  intro B sub
  by_cases empty : B.length=0
  · have k0 : (0:ℝ)≤logarithmicLoss := by exact_mod_cast logarithmicLoss_nonnegative
    have num : denseNumerator n B.length=0 := by simp [denseNumerator,empty]
    rw [num,Nat.cast_zero,zero_div,zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (Nat.cast_nonneg _)
  have inside : ∀p∈B.toFinset,p∈squarePoints n := fun p hp=>sub.subset (List.mem_toFinset.mp hp)
  have nd : B.Nodup := (gridRows_nodup n 0 n).sublist sub
  have positive : 0<(HostAxisMass.allowed n B.toFinset).length := by
    rw [HostAxisMass.allowed_length n B.toFinset inside,List.toFinset_card_of_nodup nd]
    omega
  obtain ⟨c,_,_,src⟩:=give
  obtain ⟨S⟩:=src B.toFinset inside positive
  have bound:=(Rat.cast_le (K:=ℝ)).mpr (S.host_bound sub)
  push_cast at bound
  exact bound

theorem logarithmic_host_rate : ∃C : ℝ,0<C ∧ ∃N : ℕ,
    ∀n≥N,∀B : List GridPoint,B.Sublist (squarePoints n) →
      let ρ:=(B.length:ℝ)/(n:ℝ)^2
      min (3*ρ) (1+3*ρ/2)*(n:ℝ)-C*n/Real.log n≤hostMaximum B := by
  obtain ⟨C,cp,N,rate⟩:=real_rate_of_rank_rate (by exact_mod_cast logarithmicLoss_nonnegative) logarithmic_host_rank_rate
  refine ⟨C,cp,max N 1,?_⟩
  intro n hn B sub
  have np : 0<n := by have h:1≤n:=(le_max_right N 1).trans hn;omega
  have h:=rate n ((le_max_left N 1).trans hn) B sub
  rw [denseNumerator_real_leading n B.length np] at h
  exact h

/-- The square theorem's lower bound is now also proved using H=log n. -/
theorem logarithmic_square_rate : PaperStatements.SquareRate := by
  obtain ⟨C,cp,N,rate⟩:=logarithmic_host_rate
  refine ⟨C,cp,max N 2,?_⟩
  intro n hn
  have n2 : 2≤n := (le_max_right N 2).trans hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have density : ((squarePoints n).length:ℝ)/(n:ℝ)^2=1 := by
    change ((rectanglePoints n n).length:ℝ)/(n:ℝ)^2=1
    rw [length_rectanglePoints]
    push_cast
    field_simp
  have h:=rate n ((le_max_left N 2).trans hn) (squarePoints n) (List.Sublist.refl _)
  dsimp only at h
  rw [density] at h
  norm_num at h
  have up:=thiele_upper n2
  refine ⟨?_,by omega⟩
  change 5*(n:ℝ)/2-C*n/Real.log n≤hostMaximum (squarePoints n)
  nlinarith only [h]

theorem logarithmic_square_limit : PaperStatements.SquareLimit := by
  obtain ⟨C,_,N,rate⟩:=logarithmic_square_rate
  apply SquareDeletion.limit_from_rate (C:=C)
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have lower:=(rate n ((le_max_left N 2).trans hn)).1
  have up:=thiele_upper ((le_max_right N 2).trans hn)
  refine ⟨lower,?_⟩
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by exact_mod_cast (show F n*2≤5*n by omega))

end
end NoFourCircle.PrescribedBandwidth
