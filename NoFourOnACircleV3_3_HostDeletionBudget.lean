import NoFourOnACircleV3_3_HostActualObstructions
import NoFourOnACircleV3_2_DeletionBudget
import NoFourOnACircleV3_2_ThirdPrivateBudget

/-! # Finite deletion budget with the external asymmetric count displayed separately -/
namespace NoFourCircle.HostDeletion
open SquareDeletion ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open FirstDirections FirstSource PaperScale TwoColourPopulation ThirdGraph JointPattern BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {c : ℝ} {n : ℕ} {host : Finset GridPoint} (E : HostPopulation.Construction c n host) (w : HostThird.LoadWindow (HostTransfer.modelData E))
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n)

theorem finite_family_deletion_from_caps (ordinaryCap coarseQuartetCap : ℚ)
    (up : 0≤ordinaryCap) (vp : 0≤coarseQuartetCap)
    (ordinary : ∀Z : Finset ThirdLayer.Site,Z⊆grid n→Z.card=4→nonSpecial Z→
      (actualUnion E w degrees).average (fun Y=>event Y Z)≤ordinaryCap/(n:ℚ)^4)
    (coarse : ∀Z : Finset ThirdLayer.Site,Z⊆grid n→Z.card=4→
      (actualUnion E w degrees).average (fun Y=>event Y Z)≤coarseQuartetCap*E.H^16/(n:ℚ)^4)
    (room : E.H^2600≤(n:ℚ)) :
    (∑z∈ordinaryFamily n (R n)∪exceptionalShapes n (R n),(actualUnion E w degrees).average (fun S=>event S z))
      ≤(496*ordinaryCap+768*coarseQuartetCap)*n/(R n:ℚ):=by
  let P:=actualUnion E w degrees
  let f (z : Finset Site):=P.average (fun y=>event y z)
  let O:=ordinaryFamily n (R n);let T:=exceptionalShapes n (R n)
  let U:=ordinaryCap/(n:ℚ)^4;let V:=coarseQuartetCap*E.H^16/(n:ℚ)^4
  have n0 : (0:ℚ)<n:=by exact_mod_cast E.positive
  have r0 : (0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have h1 : (1:ℚ)≤E.H:=by linarith only [E.width]
  have un : 0≤U:=div_nonneg up (pow_nonneg n0.le _)
  have vn : 0≤V:=div_nonneg (mul_nonneg vp (pow_nonneg (zero_le_one.trans h1) _)) (pow_nonneg n0.le _)
  have non (z) : 0≤f z:=by
    apply Finset.sum_nonneg;intro i _;apply mul_nonneg (P.nonneg i);change 0≤(if z⊆P.outcome i then (1:ℚ) else 0);split <;> norm_num
  have capOrd (z) (hz : z∈O) : f z≤U:=by
    obtain ⟨base,safe⟩:=Finset.mem_filter.mp hz
    have mem : z∈boardFours n:=by rcases Finset.mem_union.mp base with h|h <;> exact (Finset.mem_filter.mp h).1
    have b:=Finset.mem_powersetCard.mp mem
    exact ordinary z b.1 b.2 safe
  have capCoarse (z) (mem : z∈boardFours n) : f z≤V:=
    coarse z (Finset.mem_powersetCard.mp mem).1 (Finset.mem_powersetCard.mp mem).2
  have cf (B : Finset (Finset Site)) (val : ℚ) (hb : ∀z∈B,f z≤val) :
      (∑z∈B,f z)≤B.card*val:=by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hb
  have Ocount : (O.card:ℚ)≤496*(n:ℚ)^5/R n:=by
    apply (le_div_iff₀ r0).mpr
    simpa only [mul_comm (O.card:ℚ)] using (show (R n:ℚ)*O.card≤496*(n:ℚ)^5 by exact_mod_cast ordinary_count n (R n) E.window.positiveR)
  have Tcount : (T.card:ℚ)≤768*(n:ℚ)^4/R n:=by
    apply (le_div_iff₀ r0).mpr
    simpa only [mul_comm (T.card:ℚ)] using (show (R n:ℚ)*T.card≤768*(n:ℚ)^4 by exact_mod_cast exceptional_shapes_count n (R n) E.window.positiveR)
  have Hsmall:E.H^16≤(n:ℚ):=(pow_le_pow_right₀ h1 (by decide : 16≤2600)).trans room
  have ob : (∑z∈O,f z)≤496*ordinaryCap*n/R n:=by
    apply (cf O U capOrd).trans ((mul_le_mul_of_nonneg_right Ocount un).trans_eq ?_)
    dsimp only [U];field_simp
  have exc : (∑z∈T,f z)≤768*coarseQuartetCap*n/R n:=by
    apply (cf T V (fun _ h=>capCoarse _ (Finset.mem_filter.mp h).1)).trans ((mul_le_mul_of_nonneg_right Tcount vn).trans ?_)
    calc
      _=768*coarseQuartetCap*E.H^16/R n:=by dsimp only [V];field_simp
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hsmall (by positivity)) r0.le
  exact (sum_union_cap O T f non).trans ((add_le_add ob exc).trans_eq (by ring))

theorem finite_deletion_from_caps (ordinaryCap coarseQuartetCap : ℚ)
    (up : 0≤ordinaryCap) (vp : 0≤coarseQuartetCap)
    (ordinary : ∀Z : Finset ThirdLayer.Site,Z⊆grid n→Z.card=4→nonSpecial Z→
      (actualUnion E w degrees).average (fun Y=>event Y Z)≤ordinaryCap/(n:ℚ)^4)
    (coarse : ∀Z : Finset ThirdLayer.Site,Z⊆grid n→Z.card=4→
      (actualUnion E w degrees).average (fun Y=>event Y Z)≤coarseQuartetCap*E.H^16/(n:ℚ)^4)
    (room : E.H^2600≤(n:ℚ)) :
    Alteration.expectedObstructions (actualExperiment E w degrees).trials≤(496*ordinaryCap+768*coarseQuartetCap)*n/(R n:ℚ)+
      (asymmetric n).card*(coarseQuartetCap*E.H^16/(n:ℚ)^4):=by
  let P:=actualUnion E w degrees
  let f (z : Finset Site):=P.average (fun y=>event y z)
  let O:=ordinaryFamily n (R n) ∪ exceptionalShapes n (R n)
  let A:=asymmetric n
  let V:=coarseQuartetCap*E.H^16/(n:ℚ)^4
  have non (z) : 0≤f z:=by
    apply Finset.sum_nonneg;intro i _;apply mul_nonneg (P.nonneg i);change 0≤(if z⊆P.outcome i then (1:ℚ) else 0);split <;> norm_num
  have lim (z) (hz : z∈A) : f z≤V:=by
    have box:=Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz).1
    exact coarse z box.1 box.2
  rw [show Alteration.expectedObstructions (actualExperiment E w degrees).trials=∑z∈O∪A,f z from obstruction_mean P _ _]
  apply (sum_union_cap O A f non).trans
  exact add_le_add (finite_family_deletion_from_caps E w degrees ordinaryCap coarseQuartetCap up vp ordinary coarse room)
    (by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum lim)

end
end NoFourCircle.HostDeletion
