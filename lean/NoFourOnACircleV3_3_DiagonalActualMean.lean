import NoFourOnACircleV3_3_DiagonalOldMass
import NoFourOnACircleV3_3_DiagonalActualGeometry

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open Filter Real TwoColourPopulation ThirdLayer.PopulationTransfer FirstSource
open ThirdLayer.HostGenericTransfer RootTestGeometry RootTestVariance JointPattern.Grid
open FirstDirections PaperScale ThirdLayer.SquareReference ThirdLayer.ThirdSpread ThirdGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

/-- Marginalization over the actual conditional third-layer draw. -/
theorem sigma_marginal {α β : Type} (P : Population α) (Q : P.Ω→Population β) (f : P.Ω→ℚ) :
    (∑ij : Σi : P.Ω,(Q i).Ω,P.mass ij.1*(Q ij.1).mass ij.2*f ij.1)=
      ∑i,P.mass i*f i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro i _
  change (∑j,P.mass i*(Q i).mass j*f i)=_
  calc
    _=P.mass i*(∑j,(Q i).mass j)*f i:=by rw [←Finset.sum_mul,←Finset.mul_sum]
    _=P.mass i*f i:=by rw [(Q i).total,mul_one]

/-- Integrating a per-outcome resource inequality retains the old source's law. -/
theorem sigma_resource {α β : Type} (P : Population α) (Q : P.Ω→Population β)
    (labels : (Σi : P.Ω,(Q i).Ω)→ℚ) (chords old : P.Ω→ℚ) (n : ℕ)
    (resource : ∀ij, labels ij+2*old ij.1≤chords ij.1+5*n) :
    (∑ij,P.mass ij.1*(Q ij.1).mass ij.2*labels ij)≤
      (∑i,P.mass i*chords i)+5*n-2*(∑i,P.mass i*old i) := by
  have each ij : P.mass ij.1*(Q ij.1).mass ij.2*labels ij≤
      P.mass ij.1*(Q ij.1).mass ij.2*(chords ij.1+5*n-2*old ij.1):=
    mul_le_mul_of_nonneg_left (by linarith only [resource ij]) (mul_nonneg (P.nonneg _) ((Q _).nonneg _))
  apply (Finset.sum_le_sum (fun ij (_ : ij∈Finset.univ)=>each ij)).trans_eq
  simp_rw [mul_sub,mul_add]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sigma_marginal P Q chords,sigma_marginal P Q (fun _=>5*n)]
  have twice : (∑ij : Σi : P.Ω,(Q i).Ω,P.mass ij.1*(Q ij.1).mass ij.2*(2*old ij.1))=
      2*(∑ij : Σi : P.Ω,(Q i).Ω,P.mass ij.1*(Q ij.1).mass ij.2*old ij.1):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro ij _;ring
  rw [twice,sigma_marginal P Q old,←Finset.sum_mul,P.total,one_mul]

def actualExpectedLabels {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) : ℚ :=
  (actualUnion E w degrees).average (fun Y=>((diagonalLabels (Y.image point)).card:ℚ))

def hostActualExpectedLabels {c n} (E : HostPopulation.Construction c n (squareHost n))
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n) : ℚ :=
  (HostDeletion.actualUnion E w degrees).average (fun Y=>((diagonalLabels (Y.image point)).card:ℚ))


theorem square_resource_mean {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    actualExpectedLabels E w degrees≤expectedOld E+5*n-2*oldSize E := by
  apply sigma_resource E.population (actualLast E w degrees)
    (fun o=>((diagonalLabels (((actualUnion E w degrees).outcome o).image point)).card:ℚ))
    (fun j=>(oldChords n (E.population.outcome j).1 (E.population.outcome j).2:ℚ))
    (fun j=>(((E.population.outcome j).1.toFinset∪(E.population.outcome j).2.toFinset).card:ℚ)) n
  intro o
  have supp:=TwoColourPopulation.joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support o.1
  have card:=old_chords_card (E.population.outcome o.1).1 (E.population.outcome o.1).2
    (fun p hp=>List.mem_toFinset.mp (supp.2.1.1 (List.mem_toFinset.mpr hp)))
    (fun p hp=>List.mem_toFinset.mp (supp.2.2.1.1 (List.mem_toFinset.mpr hp)))
  have r:=actual_square_label_resource E w degrees o
  rw [←card] at r
  exact_mod_cast r

theorem host_resource_mean {c n} (E : HostPopulation.Construction c n (squareHost n))
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n) :
    hostActualExpectedLabels E w degrees≤hostExpectedOld E+5*n-2*hostOldSize E := by
  apply sigma_resource E.population (HostThird.actualLast E w degrees)
    (fun o=>((diagonalLabels (((HostDeletion.actualUnion E w degrees).outcome o).image point)).card:ℚ))
    (fun j=>(oldChords n (E.population.outcome j).1 (E.population.outcome j).2:ℚ))
    (fun j=>(((E.population.outcome j).1.toFinset∪(E.population.outcome j).2.toFinset).card:ℚ)) n
  intro o
  have supp:=(HostTransfer.support E o.1).1
  have card:=old_chords_card (E.population.outcome o.1).1 (E.population.outcome o.1).2
    (fun p hp=>List.mem_toFinset.mp (supp.2.1.1 (List.mem_toFinset.mpr hp)))
    (fun p hp=>List.mem_toFinset.mp (supp.2.2.1.1 (List.mem_toFinset.mpr hp)))
  have r:=actual_host_label_resource E w degrees o
  rw [←card] at r
  exact_mod_cast r


theorem square_labels_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : Construction c n) (w : MomentPaperWindow E)
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
      PatternLaw E→NearUnit E→(E.H:ℝ)≤H n→
        (actualExpectedLabels E w degrees:ℝ)≤(5/3+labelLoss n)*(n:ℝ) := by
  filter_upwards [square_chord_asymptotic allowed,square_old_size_asymptotic allowed] with n ch old
  intro c E w degrees law near wide
  have res : (actualExpectedLabels E w degrees:ℝ)≤(expectedOld E:ℝ)+5*n-2*(oldSize E:ℝ):=by
    exact_mod_cast square_resource_mean E w degrees
  simpa only [labelLoss,add_assoc] using label_five_thirds res (ch c E law near wide) (old c E law near wide)

theorem host_labels_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : HostPopulation.Construction c n (squareHost n))
      (w : HostThird.LoadWindow (HostTransfer.modelData E))
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n),
      HostPopulation.PatternLaw E→HostThird.NearUnit E→(E.H:ℝ)≤H n→
        (hostActualExpectedLabels E w degrees:ℝ)≤(5/3+labelLoss n)*(n:ℝ) := by
  filter_upwards [host_chord_asymptotic allowed,host_old_size_asymptotic allowed] with n ch old
  intro c E w degrees law near wide
  have res : (hostActualExpectedLabels E w degrees:ℝ)≤(hostExpectedOld E:ℝ)+5*n-2*(hostOldSize E:ℝ):=by
    exact_mod_cast host_resource_mean E w degrees
  simpa only [labelLoss,add_assoc] using label_five_thirds res (ch c E law near wide) (old c E law near wide)

/-- Closed endpoint on an actual three-layer logarithmic sampler. The same
source has all moment orders, the proved third layer, and both overview means. -/
theorem logarithmic_three_layer_diagonal_statistics : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ BandwidthImplementation.realWidth c n=log (n:ℝ) ∧
      ∃M : PrescribedBandwidth.ThreeLayerSample c n (squareHost n),
        |(hostExpectedOld M.source:ℝ)/n-2/3|≤universalError n ∧
        (hostActualExpectedLabels M.source M.load M.degrees:ℝ)≤(5/3+labelLoss n)*(n:ℝ) := by
  filter_upwards [PrescribedBandwidth.logarithmic_three_layer,
    host_labels_asymptotic PrescribedBandwidth.logarithmic_admissible,
    eventual_geometry PrescribedBandwidth.logarithmic_admissible] with n src labels geo
  obtain ⟨c,cp,width,choose⟩:=src
  have positive : 0<(HostAxisMass.allowed n (squareHost n)).length:=by
    rw [square_allowed,show (squarePoints n).length=n*n from length_rectanglePoints n n]
    exact Nat.mul_pos geo.1 geo.1
  obtain ⟨M⟩:=choose (squareHost n) (fun _ hp=>List.mem_toFinset.mp hp) positive
  have wide : (M.source.H:ℝ)≤log (n:ℝ):=width ▸ M.source.bandwidth.2
  refine ⟨c,cp,width,M,?_,labels c M.source M.load M.degrees M.law M.near wide⟩
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) M.source.α M.source.β
    (by positivity) geo.2.2.2.2.2 M.near.1 M.near.2
  exact (host_expected_old_bound M.source M.law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)).trans
    (error_majorant geo.1 (log (n:ℝ)) M.source.H M.source.α M.source.β
      (by exact_mod_cast M.source.width.le) wide geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2)

/-- Explicit epsilon form of the two o(n) claims, with no sampler/moment premise. -/
theorem logarithmic_diagonal_overview (ε : ℝ) (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ BandwidthImplementation.realWidth c n=log (n:ℝ) ∧
      ∃M : PrescribedBandwidth.ThreeLayerSample c n (squareHost n),
        |(hostExpectedOld M.source:ℝ)/n-2/3|≤ε ∧
        (hostActualExpectedLabels M.source M.load M.degrees:ℝ)/(n:ℝ)≤5/3+ε := by
  filter_upwards [logarithmic_three_layer_diagonal_statistics,
    universal_error_tends.eventually_le_const ep,label_loss_tends.eventually_le_const ep]
    with n src small loss
  obtain ⟨c,cp,width,M,chords,labels⟩:=src
  refine ⟨c,cp,width,M,chords.trans small,?_⟩
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n from M.source.positive)
  apply (div_le_iff₀ np).mpr
  exact labels.trans (mul_le_mul_of_nonneg_right (by linarith only [loss]) np.le)

end
end NoFourCircle.DiagonalOverview
