import NoFourOnACircleV3_3_HostFrozenOmissionWindow
import NoFourOnACircleV3_3_HostPaperRecordEncoding

/-! # Reinstating excluded pairs at the full prescribed-record scale -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem regular_line_bound {c n host} (E : HostPopulation.Construction c n host) (np : 0<n) (b : Direction) (x : Site) (F : LineRecords.Record Site)
    (f g : Site→Site→ℚ) (e : ℝ) (ep : 0≤e) :
    let L:=frozenSites E b x
    L.card≤n → (∀p∈L,∀q∈L,¬TwoLineRoots.bad (frozenMarks F) p q→((|f p q-g p q|:ℚ):ℝ)≤e) →
    ((|regularLine E b x F f-regularLine E b x F g|:ℚ):ℝ)≤e:=by
  intro L size each
  let Q p:=L.filter (fun q=>¬TwoLineRoots.bad (frozenMarks F) p q)
  have bound p (hp : p∈L) : ((|(∑q∈Q p,f p q)-(∑q∈Q p,g p q)|:ℚ):ℝ)≤(n:ℝ)*e:=by
    rw [←Finset.sum_sub_distrib]
    apply ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs ..)).trans
    rw [Rat.cast_sum]
    apply (Finset.sum_le_sum (g:=fun _=>e) (fun q hq=>each p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le ..).trans size) ep
  change ((|(∑p∈L,∑q∈Q p,f p q)/(n:ℚ)^2-(∑p∈L,∑q∈Q p,g p q)/(n:ℚ)^2|:ℚ):ℝ)≤e
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ)),Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,←Finset.sum_sub_distrib]
  have hn : (0:ℝ)<n:=by exact_mod_cast np
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  apply ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs ..)).trans
  rw [Rat.cast_sum]
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast size : (L.card:ℝ)≤n) (mul_nonneg hn.le ep)).trans_eq
  ring

theorem frozen_second_from_regular {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (b : Direction) (hb : b∈((HostTransfer.modelData E).model).dirs) (x : Site) (F : LineRecords.Record Site)
    (onPairs : let L:=frozenSites E b x
      ∀p∈L,∀q∈L,¬TwoLineRoots.bad (frozenMarks F) p q→
      ((|rootTerm E b x F p q-formalRootTerm E b x F p q|:ℚ):ℝ)≤4*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F:=by
  have gn : 0<realWidth c n:=Real.exp_pos _
  have between:=regular_line_bound E E.positive b x F (rootTerm E b x F) (formalRootTerm E b x F) _ (by positivity)
    (frozenSites_size E b hb x) onPairs
  have gg:=w.width.trans E.bandwidth.2
  have trial a : |1-((HostTransfer.modelData E).model).occupancy a|≤1:=by have h:=w.trial a;change 0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1 at h;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have ob:= (Rat.cast_le (K:=ℝ)).mpr (frozen_omitted_bound E lw w.first w.second trial (by exact_mod_cast w.width) b hb x F)
  rw [←frozen_physical_regular,←frozen_reference_regular] at ob
  push_cast at ob between
  let A:=(frozenMoment E b x F:ℝ)
  let B:=(frozenPrediction E b x F:ℝ)
  let C:=(regularLine E b x F (rootTerm E b x F):ℝ)
  let D:=(regularLine E b x F (formalRootTerm E b x F):ℝ)
  have tri:=abs_sub_le A C B
  have tri':=abs_sub_le C D B
  change |A-C|+|B-D|≤_ at ob
  change |C-D|≤_ at between
  rw [abs_sub_comm B D] at ob
  have small:=(show 5*(E.H:ℝ)^2600/(n:ℝ)≤10*(E.H:ℝ)^2600/(n:ℝ) by
    gcongr;norm_num).trans omissions
  have om:=ob.trans (div_le_div_of_nonneg_right small (by positivity))
  have price:=div_le_div_of_nonneg_right (spend_reserve (G:=realWidth c n) (C:=5) (by linarith only [gg]) (by linarith only [gg]))
    (show 0≤(n:ℝ)^recordSize F by positivity)
  apply le_trans _ price
  change |A-B|≤_
  rw [show 5*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F=4*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F+(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F by ring]
  linarith only [tri,tri',between,om]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
