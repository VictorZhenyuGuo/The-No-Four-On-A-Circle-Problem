import NoFourOnACircleV3_2_SquareTrials

/-! # Full weighted second moments on sparsely supported axes -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstDirections
open scoped BigOperators
noncomputable section
set_option exponentiation.threshold 12000
set_option maxRecDepth 8000

def axisMoment {c n} (E : Construction c n) (a : Axis) :=
  let X:=asExperiment E
  let m:=model E
  ∑o∈X.atoms,X.law.mass o*(axisLoad m.heavy (X.first o) (X.second o) m.grid (m.raw (X.first o) (X.second o)) a/(n:ℚ))^2

def reflectedSupport {c n} (E : Construction c n) (a : Axis) := reflectedPairs (grid n) (model E).heavy a

def physicalRetained {c n} (E : Construction c n) (a : Axis) :=
  let X:=asExperiment E
  retained (angleSet n) (reflectedSupport E a) (meanPair X.atoms X.law.mass X.first X.second (model E) a)/(n:ℚ)^2

theorem full_pair_sum {c n} (E : Construction c n) (a : Axis) :
    let X:=asExperiment E
    let m:=model E
    let A:=reflectedSupport E a
    axisMoment E a=(∑e∈A,∑f∈A,meanPair X.atoms X.law.mass X.first X.second m a e f)/(n:ℚ)^2 := by
  intro X m A
  apply second_moment_eq X.atoms X.law.mass X.first X.second m a n (grid n).nodup_toList (Finset.toList_toFinset _)
  intro j _ x hx
  have h:=physical_history X m rfl E.support j
  exact (List.mem_append.mp hx).elim (h.first x) (h.second x)

theorem retained_loss {c n} (E : Construction c n) (a : Axis) :
    |axisMoment E a-physicalRetained E a|≤omittedMass E a := by
  rw [full_pair_sum]
  apply scaled_omit _ _ _ _ (sq_nonneg _)

theorem sparse_actual {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (a : Axis) (sparse : (reflectedSupport E a).card≤n) :
    |axisMoment E a|≤((2:ℚ)^512*(9*E.H)^4)^2*(8*W E.H)/(n:ℚ) := by
  let X:=asExperiment E
  let m:=model E
  let A:=reflectedSupport E a
  let w:=(2:ℚ)^512*(9*E.H)^4
  let K:=8*W E.H/(n:ℚ)
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have w0 : 0≤w := by dsimp [w];positivity
  have K0 : 0≤K := by dsimp [K,W];positivity
  have each (e) (he : e∈A) (f) (hf : f∈A) : |meanPair X.atoms X.law.mass X.first X.second m a e f|≤w^2*K := by
    have p:=((mem_pairs ..).mp he)
    have q:=((mem_pairs ..).mp hf)
    apply per_pair _ _ _ _ _ _ _ _ _ _ w0 (fun o _=>X.law.nonneg o) p.2.2.2.2 q.2.2.2.2
      (fun o _=>⟨square_weight_cap E α β _ _ e.1 p.1,square_weight_cap E α β _ _ f.1 q.1⟩)
    apply le_trans _ (old_single E α e.2)
    apply Finset.sum_le_sum
    intro o _
    change (if e.2∈X.first o++X.second o ∧ f.2∈X.first o++X.second o then X.law.mass o else 0) ≤ (if e.2∈X.first o++X.second o then X.law.mass o else 0)
    split_ifs <;> first | exact le_rfl | exact X.law.nonneg _ | simp_all
  let F:=meanPair X.atoms X.law.mass X.first X.second m a
  have all : |∑e∈A,∑f∈A,F e f|≤(A.card:ℚ)^2*(w^2*K) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun e he=>(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (each e he)))).trans_eq
    simp [sq,mul_assoc]
  rw [full_pair_sum,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  apply (div_le_iff₀ (sq_pos_of_pos nn)).mpr
  apply all.trans
  have sz : (A.card:ℚ)≤n := by exact_mod_cast sparse
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) sz 2) (mul_nonneg (sq_nonneg _) K0)).trans_eq (by dsimp [w,K];ring)

end
end NoFourCircle.ThirdLayer.SquareReference
