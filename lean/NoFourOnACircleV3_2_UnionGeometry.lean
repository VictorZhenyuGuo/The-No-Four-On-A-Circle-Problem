import NoFourOnACircleV3_2_HeavySupport
import NoFourOnACircleV3_2_ThirdExperiment
import NoFourOnACircleV3_2_ThirdSize
import NoFourOnACircleV3_2_SharpThirdSpread

/-! # Unconditional law and support of a square three-stage sample -/
namespace NoFourCircle.ThirdGraph
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.ThirdSpread ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open ThirdLayer.FixedOrder ThirdLayer.AxisVacancy TwoColourPopulation PaperScale FirstDirections ProbeGraph BandwidthImplementation JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 2400

variable {c : ℝ} {n : ℕ} (E : Construction c n) (w : MomentPaperWindow E)
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)

abbrev actualUnion := unionLaw E (actualLast E w degrees)

private theorem actual_support (o : (actualUnion E w degrees).Ω) :
    let X:=asExperiment E;let h:=physical E w degrees o.1
    Support E (X.first o.1) (X.second o.1) ((h.layer E.window E.positive).outcome o.2):=by
  intro X h
  have v:=h.supported E.window E.positive o.2
  exact ⟨physical_history X (model E) rfl E.support o.1,v.1,v.2⟩

theorem union_board (o : (actualUnion E w degrees).Ω) : (actualUnion E w degrees).outcome o⊆grid n:=by
  let X:=asExperiment E;let h:=physical E w degrees o.1
  let N:=(h.layer E.window E.positive).outcome o.2
  have support:=actual_support E w degrees o
  intro x hx
  change x∈(X.first o.1).toFinset∪(X.second o.1).toFinset∪(N.map FirstLineGraph.coordinates).toFinset at hx
  simp only [Finset.mem_union,List.mem_toFinset] at hx
  rcases hx with (hs|ht)|hn
  · exact support.old.first _ hs
  · exact support.old.second _ ht
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hn;exact square_coords_mem i

theorem union_heavy_line (o : (actualUnion E w degrees).Ω) (d p : ThirdLayer.Site)
    (hd : d∈FirstDirections.heavy (R n)) :
    (((actualUnion E w degrees).outcome o).filter (fun u=>aligned d p u)).card≤3:=
  support_line (actual_support E w degrees o) d p (Finset.mem_toList.mpr hd)

theorem union_heavy_axis (o : (actualUnion E w degrees).Ω) (x y z t : ThirdLayer.Site)
    (ux : x∈(actualUnion E w degrees).outcome o) (uy : y∈(actualUnion E w degrees).outcome o)
    (uz : z∈(actualUnion E w degrees).outcome o) (ut : t∈(actualUnion E w degrees).outcome o)
    (nx : x≠y) (nz : z≠t) (hx : (model E).heavy x y=true) (hz : (model E).heavy z t=true)
    (eq : axisOf x y=axisOf z t) : (x=z ∧ y=t) ∨ (x=t ∧ y=z):=
  support_axis (actual_support E w degrees o) x y z t ux uy uz ut nx nz hx hz eq

theorem actual_ordinary_four (law : PatternLaw E) (rank : 20≤R n)
    (loss : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card≤4) (safe : nonSpecial Z) :
    (actualUnion E w degrees).average (fun Y=>event Y Z)≤ordinaryCap/(n:ℚ)^Z.card:=
  ordinary_four E law w rank loss _ (actual_spread E w degrees) Z box size safe

theorem actual_coarse_four (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card≤4) :
    let K:=max (2*SecondGraph.W E.H) (weightBound E.H)
    (actualUnion E w degrees).average (fun Y=>event Y Z)≤8*(2*K/(n:ℚ))^Z.card:=
  coarse_four E w _ (actual_spread E w degrees) Z box size

def coarseQuartetCap : ℚ:=8*(2*rootCap)^4

theorem actual_coarse_quartet (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card=4) :
    (actualUnion E w degrees).average (fun Y=>event Y Z)≤coarseQuartetCap*E.H^16/(n:ℚ)^4:=by
  have H : 1≤E.H:=by linarith only [E.width]
  have h0:=zero_le_one.trans H
  have pos : 0<(n:ℚ):=by exact_mod_cast E.positive
  have eq : weightBound E.H=rootCap*E.H^4:=by unfold weightBound rootCap;ring
  have b : 2*SecondGraph.W E.H≤weightBound E.H:=by
    have h : (1+E.H)^4≤(2*E.H)^4:=pow_le_pow_left₀ (by linarith only [H]) (by linarith only [H]) _
    have t:=mul_le_mul_of_nonneg_right (show (32:ℚ)≤rootCap by norm_num [rootCap]) (pow_nonneg h0 4)
    dsimp only [SecondGraph.W];rw [eq];nlinarith only [h,t]
  have law:=actual_coarse_four E w degrees Z box size.le
  dsimp only at law
  rw [max_eq_right b,size,eq,div_pow] at law
  apply law.trans_eq;unfold coarseQuartetCap;ring

end
end NoFourCircle.ThirdGraph
