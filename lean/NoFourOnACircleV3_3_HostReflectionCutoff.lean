import NoFourOnACircleV3_3_HostFixedReflectionLaw
import NoFourOnACircleV3_3_HostReflectionTails

/-! # Full physical versus formal moments of each regular reflected pair -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section

theorem regular_pair_cutoff {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n) (i : Index (R n)) (z : ℤ) (e f : Chord)
    (he : e∈reflectedSupport E (commonAxis i z)) (hf : f∈reflectedSupport E (commonAxis i z))
    (reg : ¬Exceptional (angleSet n) e f) :
    let b:=direction (R n) i
    let k:=truncationOrder n
    let xs:=remainingMasses E b e f
    let B:=pairBase E b (commonAxis i z) e f
    ((|polyMean E (cutoffPair (HostTransfer.modelData E).model n b k e f)-B*Bonferroni.alternate xs k|:ℚ):ℝ)+
    ((|polyMean E (nextPair (HostTransfer.modelData E).model n b k e f)-B*Bonferroni.elementary xs k|:ℚ):ℝ)≤
      24*(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
  intro b k xs B
  have gpos : 0<realWidth c n:=Real.exp_pos _
  apply pair_cutoff_budget E w load e f ((mem_pairs ..).mp (reflected_grid E _ he)).1 ((mem_pairs ..).mp (reflected_grid E _ hf)).1 (reflected_host E he).1 (reflected_host E hf).1 b k B _ (by positivity)
  dsimp only
  intro T sub ord
  have eh:=reflected_grid E _ he
  have fh:=reflected_grid E _ hf
  rw [heavy_eq (HostTransfer.modelData E).model rfl] at eh fh
  have res:=fixed_reflection_law E law load w rank i z e f eh fh (reflected_host E he) (reflected_host E hf) reg T sub ord
  dsimp only at res
  rw [partner_sum,partner_sum] at res
  have ident : (1-(HostTransfer.modelData E).model.occupancy (commonAxis i z))*(retainedPartner E b e/(n:ℚ))*(retainedPartner E b f/(n:ℚ))=B:=by change (1-(HostTransfer.modelData E).occupancy (commonAxis i z))*(retainedPartner E b e/(n:ℚ))*(retainedPartner E b f/(n:ℚ))=B;dsimp [B,pairBase];ring
  change _*((|fixedMean E _ T-(1-(HostTransfer.modelData E).model.occupancy (commonAxis i z))*(retainedPartner E b e/(n:ℚ))*(retainedPartner E b f/(n:ℚ))*positiveProduct E T|:ℚ):ℝ)≤_ at res
  rw [ident] at res
  exact res

theorem regular_pair_moment {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n) (i : Index (R n)) (z : ℤ) (e f : Chord)
    (he : e∈reflectedSupport E (commonAxis i z)) (hf : f∈reflectedSupport E (commonAxis i z))
    (reg : ¬Exceptional (angleSet n) e f) :
    ((|actualPair E (commonAxis i z) e f-fullBase E (direction (R n) i) (commonAxis i z) e f|:ℚ):ℝ)≤
      25*(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
  let b:=direction (R n) i
  let a:=commonAxis i z
  let k:=truncationOrder n
  have cut:=regular_pair_cutoff E law w load rank i z e f he hf reg
  obtain ⟨fo,re,ta⟩:=pair_tails E w load b a e f (List.mem_toFinset.mp ((mem_pairs ..).mp he).1) (List.mem_toFinset.mp ((mem_pairs ..).mp hf).1)
  have ph:=physical_tail_at E a b k e f he hf
  let XS:=remainingMasses E b e f
  let B:=pairBase E b a e f
  let C:=(polyMean E (cutoffPair (HostTransfer.modelData E).model n b k e f):ℝ)
  let N:=(polyMean E (nextPair (HostTransfer.modelData E).model n b k e f):ℝ)
  let D:=((B*Bonferroni.alternate XS k:ℚ):ℝ)
  let T:=((B*Bonferroni.elementary XS k:ℚ):ℝ)
  let t:=(((2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^2:ℚ):ℝ)
  have p : |(actualPair E a e f:ℝ)-C|≤N+0:=by simpa only [Rat.cast_abs,Rat.cast_sub,add_zero] using (Rat.cast_le (K:=ℝ)).mpr ph
  have q : |(fullBase E b a e f:ℝ)-D|≤t:=by simpa only [Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr fo
  have v : |T|≤t:=by simpa only [Rat.cast_abs] using (Rat.cast_le (K:=ℝ)).mpr re
  have all:=combine_discrepancy p q v (show 0+2*t≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^2 by simpa only [zero_add] using ta)
  have u : |C-D|+|N-T|≤24*(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
    simpa only [Rat.cast_abs,Rat.cast_sub] using cut
  rw [Rat.cast_abs,Rat.cast_sub]
  change |(actualPair E a e f:ℝ)-(fullBase E b a e f:ℝ)|≤_
  apply all.trans ((add_le_add u (le_refl _)).trans_eq ?_)
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
