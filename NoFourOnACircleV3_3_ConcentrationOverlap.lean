import NoFourOnACircleV3_3_ConcentrationVariance

/-! # Vanishing overlap loss on the actual two-layer sampler -/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation PaperScale ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev overlapStratum (n r k : ℕ) (b : Bool) :=
  pairStratum (overlaps (lightFamily n r)) k b

private theorem overlap_subset (n r k : ℕ) (b : Bool) :
    overlapStratum n r k b ⊆ CollinearPairs.stratum n r k b := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
    (Finset.mem_filter.mp hp).2⟩

private theorem overlap_stratum_empty {n r k : ℕ} (hk : k≤4 ∨ 8≤k) (b : Bool) :
    overlapStratum n r k b=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have full := overlap_subset n r k b hp
  have sz := CollinearPairs.stratum_size full
  have inter := CollinearPairs.stratum_inter full
  have mem := Finset.mem_product.mp (CollinearPairs.stratum_subset n r k b full)
  have apart := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  rcases hk with small|large
  · have eq1 : p.1=p.1∪p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [sz,CollinearPairs.family_four mem.1];exact small)
    have eq2 : p.2=p.1∪p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [sz,CollinearPairs.family_four mem.2];exact small)
    exact apart.1 (eq1.trans eq2.symm)
  · have zero : (p.1∩p.2).card=0 := by omega
    exact apart.2 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp zero))

private theorem overlap_exceptional_empty {n r k : ℕ} (hr : 1≤r) (rn : r≤n) (hk : k≤6) :
    overlapStratum n r k false=∅ := by
  have sub := overlap_subset n r k false
  rw [CollinearPairs.stratum_small_exceptional hr rn hk] at sub
  exact Finset.subset_empty.mp sub

private theorem overlap_expand {c n} (E : Construction c n) (both : Bool) :
    strataBudget E both (overlaps (lightFamily n (R n))) 8 =
      (overlapStratum n (R n) 5 true).card*patternBudget E both 5 true +
      (overlapStratum n (R n) 6 true).card*patternBudget E both 6 true +
      (overlapStratum n (R n) 7 true).card*patternBudget E both 7 true +
      (overlapStratum n (R n) 7 false).card*patternBudget E both 7 false := by
  have small (k : ℕ) (hk : k≤6) := overlap_exceptional_empty E.window.positiveR (cutoff_le_n E.positive) hk
  have outside (k : ℕ) (hk : k≤4 ∨ 8≤k) (b : Bool) := overlap_stratum_empty (n:=n) (r:=R n) hk b
  unfold strataBudget
  norm_num [Finset.sum_range_succ,small,outside]
  ring

def rawOverlapBudget (n : ℕ) : ℝ :=
  let N : ℝ := (lightFamily n (R n)).card
  let r : ℝ := R n
  let x : ℝ := n
  (20000*x^6/r^2)*(64/x^5) + (82944*x^7/r^3)*(128/x^6) +
    (256*x^8/r^2)*(256/x^7) +
    (262144*N*x^2*((n.log2:ℝ)+1))*(4*x^(1/1000:ℝ)/x^7)

theorem actual_overlap_raw {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (rank : 8≤R n)
    (env : ∀k≤8,envelope n E.H k≤1)
    (coarse : ∀k≤8,(2*(SecondGraph.W E.H:ℝ))^k≤(n:ℝ)^(1/1000:ℝ)) :
    (E.population.average (overlapCount both (lightFamily n (R n))):ℝ) ≤ rawOverlapBudget n := by
  have bound := overlap_first_moment_budget E law w both (lightFamily n (R n)) rank lightFamily_four
  rw [overlap_expand] at bound
  have rn := cutoff_le_n E.positive
  have rp : (0:ℝ)<R n := by exact_mod_cast E.window.positiveR
  let N : ℝ := (lightFamily n (R n)).card
  have sub (k b) : (overlapStratum n (R n) k b).card≤(CollinearPairs.stratum n (R n) k b).card :=
    Finset.card_le_card (overlap_subset n (R n) k b)
  have b5 : ((overlapStratum n (R n) 5 true).card:ℝ) ≤ 20000*(n:ℝ)^6/(R n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := (Nat.mul_le_mul_left ((R n)^2) (sub 5 true)).trans (CollinearPairs.stratum5_bound E.window.positiveR rn true)
    exact_mod_cast (by simpa only [mul_comm] using h)
  have b6 : ((overlapStratum n (R n) 6 true).card:ℝ) ≤ 82944*(n:ℝ)^7/(R n:ℝ)^3 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := (Nat.mul_le_mul_left ((R n)^3) (sub 6 true)).trans (CollinearPairs.stratum6_bound E.window.positiveR rn true)
    exact_mod_cast (by simpa only [mul_comm] using h)
  have b7 : ((overlapStratum n (R n) 7 true).card:ℝ) ≤ 256*(n:ℝ)^8/(R n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := (Nat.mul_le_mul_left ((R n)^2) (sub 7 true)).trans (CollinearPairs.stratum7_bound E.window.positiveR rn true)
    exact_mod_cast (by simpa only [mul_comm] using h)
  have e7 : ((overlapStratum n (R n) 7 false).card:ℝ) ≤ 262144*N*(n:ℝ)^2*((n.log2:ℝ)+1) := by
    dsimp only [N]
    exact_mod_cast (sub 7 false).trans (CollinearPairs.stratum7_exceptional E.window.positiveR rn)
  have term {k b U} (card : ((overlapStratum n (R n) k b).card:ℝ)≤U)
      {V : ℝ} (budget : patternBudget E both k b≤V) :
      ((overlapStratum n (R n) k b).card:ℝ)*patternBudget E both k b ≤ U*V :=
    mul_le_mul card budget (budget_nonneg E w both b k) (Nat.cast_nonneg _ |>.trans card)
  have t5 := term b5 (regular_budget_small E w both 5 (env 5 (by decide)))
  have t6 := term b6 (regular_budget_small E w both 6 (env 6 (by decide)))
  have t7 := term b7 (regular_budget_small E w both 7 (env 7 (by decide)))
  have u7 := term e7 (exceptional_budget E w both 7 (env 7 (by decide)) (coarse 7 (by decide)))
  apply bound.trans
  unfold rawOverlapBudget
  norm_num only [show (2:ℝ)^(5+1)=64 by norm_num,show (2:ℝ)^(6+1)=128 by norm_num,
    show (2:ℝ)^(7+1)=256 by norm_num] at t5 t6 t7
  exact add_le_add (add_le_add (add_le_add t5 t6) t7) u7

theorem normalized_rawOverlap {c n} (E : Construction c n) :
    (R n:ℝ)/(n:ℝ)*rawOverlapBudget n ≤ overlapLimitError n := by
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have rp : (1:ℝ)≤R n := by exact_mod_cast E.window.positiveR
  have rp0 : (0:ℝ)<R n := zero_lt_one.trans_le rp
  have normalized : (R n:ℝ)/(n:ℝ)*rawOverlapBudget n =
      1345536/(R n:ℝ)+10616832/(R n:ℝ)^2+
        1048576*geometricMass n*((n.log2:ℝ)+1)*((n:ℝ)^(1/1000:ℝ)/(n:ℝ)) := by
    rw [geometricMass_eq E]
    unfold rawOverlapBudget
    dsimp only
    field_simp
    ring
  have denom : (R n:ℝ)≤(R n:ℝ)^2 := by nlinarith only [rp]
  have bound : 10616832/(R n:ℝ)^2≤10616832/(R n:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) rp0 denom
  rw [normalized,small_power_div np]
  unfold overlapLimitError
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

theorem eventually_actual_overlap {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀E : Construction c n,PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      (R n:ℝ)/(n:ℝ)*(E.population.average (overlapCount both (lightFamily n (R n))):ℝ) ≤
        overlapLimitError n := by
  filter_upwards [eventually_envelope cp,eventually_coarse_factor cp,
    PaperConstants.rank_tendsto.eventually_ge_atTop 8] with n env coarse rank
  intro E law w both
  have np : (1:ℝ)≤n := by exact_mod_cast E.positive
  have e1 : (n:ℝ)^(-(399/1000):ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos np (by norm_num)
  exact (mul_le_mul_of_nonneg_left
    (actual_overlap_raw E law w both rank (fun k hk => (env E w k hk).trans e1) (coarse E w))
    (by positivity : (0:ℝ)≤(R n:ℝ)/(n:ℝ))).trans (normalized_rawOverlap E)

end
end NoFourCircle.DeletionConcentration
