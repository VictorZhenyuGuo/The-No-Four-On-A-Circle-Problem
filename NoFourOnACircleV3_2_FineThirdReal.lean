import NoFourOnACircleV3_2_FineThirdSize
import NoFourOnACircleV3_2_FineBandwidth

/-! # The leading correction before alteration at the prescribed real bandwidth -/
namespace NoFourCircle.ThirdGraph
open Filter BandwidthImplementation TwoColourPopulation ThirdLayer.ThirdSpread ThirdLayer.SquareReference
open ThirdLayer.MergedRootLines ThirdLayer.FixedOrder PaperScale
noncomputable section

theorem real_predeletion_size : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃(E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
    NearUnit E ∧ PatternLaw E ∧ physicalComparison E ∧ LoadCaps E (2/n) ∧ ConditionalSpread E (actualLast E w ds) ∧
    (n:ℝ)*(1/2-43/(12*realWidth c n)-1849604/(realWidth c n)^7)≤(thirdMean E w ds:ℝ) ∧
    (n:ℝ)*(5/2-43/(12*realWidth c n)-1856004/(realWidth c n)^7)≤
      ((unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)):ℝ):=by
  obtain ⟨c,cp,all⟩:=paper_predeletion_size
  refine ⟨c,cp,?_⟩
  filter_upwards [all,real_seventh cp] with n data room
  obtain ⟨E,w,ds,near,law,cmp,caps,spread,third,size⟩:=data
  have pay (K:ℚ) (kp:0≤K) (b:ℚ) (v:ℚ) (claim:(n:ℚ)*(b-43/(12*E.H)-K/E.H^7)≤v) :
      (n:ℝ)*((b:ℝ)-43/(12*realWidth c n)-(4+128*(K:ℝ))/(realWidth c n)^7)≤(v:ℝ):=by
    have h:=transfer_seventh_cost E room (K:ℝ) (by exact_mod_cast kp)
    have bounds:=(Rat.cast_le (K:=ℝ)).mpr claim
    push_cast at bounds
    exact (mul_le_mul_of_nonneg_left (by linarith only [h] : (b:ℝ)-43/(12*realWidth c n)-(4+128*(K:ℝ))/(realWidth c n)^7≤(b:ℝ)-43/(12*(E.H:ℝ))-(K:ℝ)/(E.H:ℝ)^7) (Nat.cast_nonneg n)).trans bounds
  refine ⟨E,w,ds,near,law,cmp,caps,spread,?_,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,show (4:ℝ)+128*14450=1849604 by norm_num] using pay 14450 (by norm_num) (1/2) _ third
  · simpa only [Rat.cast_div,Rat.cast_ofNat,show (4:ℝ)+128*14500=1856004 by norm_num] using pay 14500 (by norm_num) (5/2) _ size

end
end NoFourCircle.ThirdGraph
