import NoFourOnACircleV3_2_RestrictedExpectation
import NoFourOnACircleV3_2_RestrictedUpper
import NoFourOnACircleV3_2_DeletionBudget
import NoFourOnACircleV3_2_NaturalRate

namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.MergedRootLines
open ThirdGraph PaperScale TwoColourPopulation Filter BandwidthImplementation
noncomputable section
open scoped Topology

theorem restricted_optimal_upper {n : ℕ} (hn : 2≤n) : 2*FRestricted n+3≤5*n:=by
  have u : FRestricted n≤(5*n-3)/2:=by
    apply restricted_max_le;intro S h
    have t:=restricted_upper n hn S h;omega
  omega

def restrictedCap : ℚ:=12800+deleteCap

theorem restricted_lower_at {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (law : PatternLaw E) (rank : 20≤R n)
    (om : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ)) (room : E.H^2600≤(n:ℚ))
    (size : (n:ℚ)*(5/2-12800/(R n:ℚ))≤(actualUnion E w ds).average (fun Z=>(Z.card:ℚ))) :
    5*(n:ℚ)/2-restrictedCap*n/(R n:ℚ)≤FRestricted n:=by
  obtain ⟨Z,good,lead⟩:=restricted_select E w ds
  have budget:=finite_family_deletion E w ds law rank om room
  have mx : (Z.card:ℚ)≤FRestricted n:=by exact_mod_cast restricted_le_max good
  change _-(∑Z∈ordinaryFamily n (R n)∪exceptionalShapes n (R n),_)≤_ at lead
  apply le_trans _ mx
  simp only [restrictedCap,div_eq_mul_inv] at budget size ⊢
  linarith only [budget,size,lead]

end
end NoFourCircle.SquareDeletion
