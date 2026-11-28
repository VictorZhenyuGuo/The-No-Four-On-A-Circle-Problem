import NoFourOnACircleV3_2_SelectorAggregate

/-! # Normalized pair and axis errors after summing all original slot subsets -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

/-- Both sides use exactly the actual indexed selector list. B includes any
retained data and its shared vacancy, and the reference elementary sums are
the original ones appearing in the paper's axis functional. -/
theorem pair_cutoff_budget {c n} (E : Construction c n) (w : MomentPaperWindow E) (e f : Chord)
    (ep : e.1∈grid n) (fp : f.1∈grid n) (b : Direction) (k : ℕ) (B : ℚ) (D : ℝ) (D0 : 0≤D)
    (one : let J:=allSelectors (R n) e f b
      let P:=times (keptRoot (model E) n e (keepForced b)) (keptRoot (model E) n f (keepForced b))
      ∀T,T.Sublist J→T.length≤k→ selectionCount k (SecondGeometry.directions (R n)).card*
        ((|fixedMean E P T-B*(T.map (fun s=>referenceSlot E s.test)).prod|:ℚ):ℝ)≤D) :
    ((|polyMean E (cutoffPair (model E) n b k e f)-
      B*Bonferroni.alternate (remainingMasses E b e f) k|:ℚ):ℝ)+
    ((|polyMean E (nextPair (model E) n b k e f)-
      B*Bonferroni.elementary (remainingMasses E b e f) k|:ℚ):ℝ)≤D:=by
  let J:=allSelectors (R n) e f b
  let P:=times (keptRoot (model E) n e (keepForced b)) (keptRoot (model E) n f (keepForced b))
  let g (s : Selector (R n)):=referenceSlot E s.test
  have slots : J.map g=remainingMasses E b e f:=by
    have h:=congrArg (List.map (referenceSlot E)) (original_slots e f b (model E) (r:=R n) rfl)
    simpa only [List.map_map,Function.comp_def] using h
  have obs:=original_pair_slices E w e f ep fp b k
  have res:=joint_slice_budget J _ k (fixedMean E P) (fun T=>B*(T.map g).prod) D D0 (selector_count (R n) e f b) one
  rw [formal_slices,formal_trunc,slots] at res
  rw [obs.1,obs.2]
  exact res

/-- Two normalized signed integral errors on any subfamily of reflected
root pairs. A per-pair e/n² estimate costs e over the entire axis. -/
theorem reflected_integral_error (n : ℕ) (hn : 0<n) (heavy : Site→Site→Bool) (a : Axis)
    (U : Finset (Chord×Chord)) (inU : U⊆(reflectedPairs (grid n) heavy a)×ˢ(reflectedPairs (grid n) heavy a))
    (f g : Chord×Chord→ℚ) (E : ℝ) (E0 : 0≤E)
    (single : ∀z∈U,((|f z|:ℚ):ℝ)+((|g z|:ℚ):ℝ)≤E/(n:ℝ)^2) :
    ((|(∑z∈U,f z)/(n:ℚ)^2|:ℚ):ℝ)+((|(∑z∈U,g z)/(n:ℚ)^2|:ℚ):ℝ)≤E:=by
  let A:=reflectedPairs (grid n) heavy a
  have sz : A.card≤n^2:=(pair_count (grid n) heavy a).trans (grid_card n)
  have pairs : U.card≤n^2*n^2:=(Finset.card_le_card inU).trans (by rw [Finset.card_product];exact Nat.mul_le_mul sz sz)
  have cap:=(Finset.sum_le_sum single).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul] : ∑_∈U,E/(n:ℝ)^2=(U.card:ℝ)*(E/(n:ℝ)^2))
  rw [Finset.sum_add_distrib,←Rat.cast_sum,←Rat.cast_sum] at cap
  have total:=(add_le_add ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs f U))
    ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs g U))).trans cap
  have n0 : (0:ℝ)<n:=by exact_mod_cast hn
  rw [abs_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ)),Rat.cast_div,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,←add_div]
  apply (div_le_iff₀ (sq_pos_of_pos n0)).mpr
  have count : (U.card:ℝ)≤(n:ℝ)^2*(n:ℝ)^2:=by exact_mod_cast pairs
  apply total.trans ((mul_le_mul_of_nonneg_right count (div_nonneg E0 (sq_nonneg _))).trans_eq ?_)
  field_simp

end
end NoFourCircle.ThirdLayer.MergedRootLines
