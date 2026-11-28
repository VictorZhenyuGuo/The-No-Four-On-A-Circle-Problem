import NoFourOnACircleV3_2_SquareDenominator
import NoFourOnACircleV3_2_SquareSourceBudget
import NoFourOnACircleV3_2_CompensationBound
/-! # Source and true weight bounds in the actual square, with numerical constants -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections RootTestGeometry PaperScale PopulationTransfer
open AxisAssignments.AllLine
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

def sourceCap (H : ℚ) : ℚ := (2:ℚ)^512+9*H

theorem sourceCap_bound {H : ℚ} (large : 100≤H) : sourceCap H≤H^520 := by
  have h1 : 1≤H := by linarith
  have two:=pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by linarith only [large] : (2:ℚ)≤H) 512
  have extra : 9*H≤H^512 := by
    have cmp:=mul_le_mul_of_nonneg_right (by linarith only [large] : (9:ℚ)≤H) (zero_le_one.trans h1)
    exact (cmp.trans_eq (by ring : H*H=H^2)).trans (pow_le_pow_right₀ h1 (by decide : 2≤512))
  have sum:=add_le_add two extra
  have x:=mul_le_mul_of_nonneg_right (by linarith only [large] : (2:ℚ)≤H) (pow_nonneg (zero_le_one.trans h1) 512)
  apply sum.trans
  exact (show H^512+H^512≤H^513 by rw [pow_succ];linarith only [x]).trans (pow_le_pow_right₀ h1 (by decide))

theorem at_least_three {c n} (E : Construction c n) : 3≤n := by
  have nr : (1:ℝ)≤n :=by exact_mod_cast E.positive
  have bn : B n≤n := by exact_mod_cast E.window.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  have rp :=E.window.positiveR
  have rank:=E.window.rank
  nlinarith only [rp,rank,bn,Nat.le_self_pow (by decide : 2≠0) (R n)]

theorem true_kernel_cap {c n} (E : Construction c n) (d p u : ThirdLayer.Site) :
    0≤(model E).K d p u ∧ (model E).K d p u≤E.H := by
  unfold Model.K
  split
  · exact grid_kernel_bounds n E.width (point p) (point d) (point u)
  · exact ⟨zero_le_one,(by linarith only [E.width])⟩

theorem square_response {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (d p : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    0≤(model E).response d p F false none ∧ |(model E).response d p F false none|≤9*E.H := by
  have cap:=factor_special (model E) d p F E.H (by linarith only [E.width]) (true_kernel_cap E d p)
    (fun a=>compensate_uniform E (at_least_three E) a α β)
  refine ⟨cap.1,(abs_of_nonneg cap.1).le.trans (cap.2.trans ?_)⟩
  split <;> linarith only [E.width]

theorem specials_four (r : ℕ) : ((inventory r).filter special).length≤4 := by
  have nd : (inventory r).Nodup := Finset.nodup_toList _
  rw [←List.toFinset_card_of_nodup (nd.filter special)]
  have sub : ((inventory r).filter special).toFinset⊆FirstDirections.heavy 1 := by
    intro d hd
    obtain ⟨hm,sp⟩:=List.mem_filter.mp (List.mem_toFinset.mp hd)
    have weight:=Finset.mem_toList.mp hm
    have ht : height d=1:=of_decide_eq_true sp
    exact Finset.mem_filter.mpr ⟨(FirstDirections.mem_box 1 d).mpr ht.le,(Finset.mem_filter.mp weight).2⟩
  exact (Finset.card_le_card sub).trans_eq (by decide)

theorem square_weight_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) (hp : p∈grid n) : |(model E).actual S T p|≤(2:ℚ)^512*(9*E.H)^4 :=
  actual_weight_cap (model E) S T p E.H ((2:ℚ)^512) (by linarith only [E.width]) (specials_four (R n))
    (fun d _=>true_kernel_cap E d p) (fun a=>compensate_uniform E (at_least_three E) a α β) (square_denominator E α β p hp)

/-- Complete numerical coefficient budget on the paper's sampler. -/
theorem square_cost_bound {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (a : Axis) (b : Direction) (k : ℕ) :
    let m:=model E
    let A:=reflectedPairs (grid n) m.heavy a
    (∑e∈A,∑f∈A,(cost (cutoffPair m n b k e f) n+cost (nextPair m n b k e f) n))/(n:ℚ)^2≤
      18*((k:ℚ)+1)*(orderFactor m k)^k*(10^9*sourceCap E.H)^16 := by
  intro m A
  have hd : (2:ℚ)^512≤sourceCap E.H := by unfold sourceCap;linarith only [E.width]
  have resp : 9*E.H≤sourceCap E.H := le_add_of_nonneg_left (by positivity)
  have d1 : 1≤sourceCap E.H := (one_le_pow₀ (by norm_num : (1:ℚ)≤2)).trans hd
  apply normalized_source_budget E.positive m rfl a b k (sourceCap E.H) d1
    (fun p hp=>(square_denominator E α β p hp).trans hd) (fun p _ d _ F=>(square_response E α β d p F).2.trans resp)
  intro p d hm
  have nz : d≠(0,0) := by
    have fw:=(Finset.mem_filter.mp (Finset.mem_toList.mp (show d∈inventory (R n) from hm))).2.1
    rintro rfl;simp [FirstDirections.forward] at fw
  exact line_card n d nz p

private theorem splitDouble {ι : Type*} (A : Finset ι) (Y Z : ι→ι→ℝ) (x : ℝ) :
    (∑e∈A,∑f∈A,(Y e f+x*Z e f))=(∑e∈A,∑f∈A,Y e f)+x*(∑e∈A,∑f∈A,Z e f) := by
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]

/-- In the full physical second moment, the only outstanding term of the
Bonferroni remainder is a deterministic geometric leading sum. The source
replacement loss is completely explicit and independent of the axis. -/
theorem square_source_replacement {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (a : Axis) (b : Direction) (k : ℕ) (rank : 68+3*k≤R n) :
    let X:=asExperiment E
    let m:=model E
    let A:=reflectedPairs (grid n) m.heavy a
    let L:=leading n E.α E.β E.H
    let M:=∑j∈X.atoms,X.law.mass j*(axisLoad m.heavy (X.first j) (X.second j) m.grid (m.raw (X.first j) (X.second j)) a/(n:ℚ))^2
    |(M:ℝ)-(∑e∈A,∑f∈A,(predicted (cutoffPair m n b k e f) L:ℝ))/(n:ℝ)^2|≤
      (∑e∈A,∑f∈A,(predicted (nextPair m n b k e f) L:ℝ))/(n:ℝ)^2+
      envelope n E.H (68+3*k)*((18*((k:ℚ)+1)*(orderFactor m k)^k*(10^9*sourceCap E.H)^16:ℚ):ℝ) := by
  intro X m A L M
  have preliminary:=square_cutoff E law a b k rank
  let Y (e f : Chord) := (predicted (nextPair m n b k e f) L:ℝ)
  let Z (e f : Chord) := (cost (cutoffPair m n b k e f) n:ℝ)+(cost (nextPair m n b k e f) n:ℝ)
  let x:=envelope n E.H (68+3*k)
  have source := (Rat.cast_le (K:=ℝ)).mpr (square_cost_bound E α β a b k)
  simp only [Rat.cast_div,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add] at source
  have pos : 0≤x := by dsimp [x,envelope];positivity
  apply preliminary.trans
  change (∑e∈A,∑f∈A,(Y e f+x*Z e f))/(n:ℝ)^2≤(∑e∈A,∑f∈A,Y e f)/(n:ℝ)^2+x*_
  rw [splitDouble,add_div,mul_div_assoc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left source pos)

end
end NoFourCircle.ThirdLayer.SquareReference
