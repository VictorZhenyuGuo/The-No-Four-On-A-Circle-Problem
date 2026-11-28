import NoFourOnACircleV3_2_RootBudget
import NoFourOnACircleV3_2_SquareCutoff
import Mathlib.Data.Nat.Choose.Bounds
/-! # Uniform source-replacement budget for the full square's two-root axis moment -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem binom_eq_choose (u v : ℕ) : Bonferroni.binom u v=u.choose v := by
  induction u generalizing v with
  | zero => cases v <;> rfl
  | succ u ih => cases v with
    | zero => rfl
    | succ v => rw [Bonferroni.binom,Nat.choose_succ_succ,ih,ih,Nat.add_comm]

theorem slots_length (p : ThirdLayer.Site) (keep : Direction→Bool) (ds : List Direction) :
    (remainingSlots p keep ds).length≤2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold remainingSlots at ih
    cases h : keep d <;>
      simp only [remainingSlots,List.flatMap_cons,h,Bool.false_eq_true,ite_false,ite_true,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ] <;> omega

theorem order_count {N M v k : ℕ} (sub : N≤M) (small : v≤k) (C : ℚ) (c1 : 1≤C) :
    (Bonferroni.binom N v:ℚ)*C^v≤(((M:ℚ)+1)*C)^k := by
  have m : N≤M+1 := by omega
  have count : (Bonferroni.binom N v:ℚ)≤((M:ℚ)+1)^v := by
    rw [binom_eq_choose]
    exact_mod_cast (Nat.choose_le_pow N v).trans (Nat.pow_le_pow_left m v)
  have c0:=zero_le_one.trans c1
  have a0 : 1≤((M:ℚ)+1)*C := one_le_mul_of_one_le_of_one_le (by simp) c1
  exact (mul_le_mul_of_nonneg_right count (pow_nonneg c0 v)).trans
    ((mul_pow ((M:ℚ)+1) C v).ge.trans (pow_le_pow_right₀ a0 small))

def orderFactor (m : Model) (k : ℕ) : ℚ := (((4*m.dirs.length:ℕ):ℚ)+1)*((68+3*k+2:ℕ):ℚ)^2

theorem pair_source_cost {n : ℕ} (np : 0<n) (m : Model) (dm : m.dirs=inventory (R n)) (e f : Chord)
    (b : Direction) (k : ℕ) (D : ℚ) (d1 : 1≤D) (eg : e.1∈grid n) (fg : f.1∈grid n)
    (den : ∀p∈grid n,|(2*m.G p)⁻¹|≤D) (responses : ∀p∈grid n,∀v∈m.dirs,∀r,|m.response v p r false none|≤D)
    (lengths : ∀p,∀v∈m.dirs,((grid n).filter (fun x=>aligned v p x=true)).card≤n) :
    cost (cutoffPair m n b k e f) n+cost (nextPair m n b k e f) n≤
      ((k:ℚ)+1)*(orderFactor m k)^k*(10^9*D)^16*cost (times (oldPoly e.2) (oldPoly f.2)) n := by
  let u:=keepForced b
  let J:=pairSlots m e f u u
  let C:=((68+3*k+2:ℕ):ℚ)^2
  let base (s : Bool):=times (selectedRoot m n e b s) (selectedRoot m n f b s)
  have size (s : Bool) : bounded (base s) 68 := by
    have keep : (m.dirs.filter u).length≤5:=dm ▸ kept_count (R n) b
    intro z hz
    cases s with
    | false =>
      have val:=times_degree (kept_degree m n e u) (kept_degree m n f u) z hz
      omega
    | true =>
      have val:=times_degree (absolute_degree m n e u) (absolute_degree m n f u) z hz
      omega
  have jLen : J.length≤4*m.dirs.length := by
    simp only [J,pairSlots,List.length_append]
    have x:=slots_length e.1 u m.dirs
    have y:=slots_length f.1 u m.dirs
    omega
  have len (t : Test) (ht : t∈J) : ((grid n).filter (fun x=>x≠t.root ∧ aligned t.dir t.root x=true)).card≤n := by
    have inside : t.dir∈m.dirs := (List.mem_append.mp ht).elim (rem_dir _ _ _ t) (rem_dir _ _ _ t)
    apply (Finset.card_le_card ?_).trans (lengths t.root t.dir inside)
    intro x hx;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2⟩
  let B:=(10^9*D)^16*cost (times (oldPoly e.2) (oldPoly f.2)) n
  have bb (s : Bool) : cost (base s) n≤B := by
    dsimp only [B];rw [old_pair_cost]
    have on (p : ThirdLayer.Site) (h : p=e.1 ∨ p=f.1) : p∈grid n := h.elim (fun eq=>eq ▸ eg) (fun eq=>eq ▸ fg)
    exact pair_base_budget np m dm e f b b s D d1 (fun p h=>den p (on p h)) (fun p h=>responses p (on p h)) (fun p _=>lengths p)
  have c1 : 1≤C := by
    apply one_le_pow₀
    exact_mod_cast (show 1≤68+3*k+2 by omega)
  let T:=orderFactor m k^k
  have one (v : ℕ) (vv : v≤k) : (Bonferroni.binom J.length v:ℚ)*C^v≤T := order_count jLen vv C c1
  have tot : (∑v∈Finset.range k,(Bonferroni.binom J.length v:ℚ)*C^v)≤(k:ℚ)*T := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.range k) (fun v hv=>one v (Finset.mem_range.mp hv).le)
  have t0 : 0≤T := by dsimp [T,orderFactor];positivity
  have p:=trunc_budget n np m.heavy (base false) 68 k (size false) J len k le_rfl
  have a:=order_budget n np m.heavy (base true) 68 k (size true) J len k le_rfl
  have pt:=p.trans (mul_le_mul tot (bb false) (budget_nonneg _ n) (mul_nonneg (Nat.cast_nonneg _) t0))
  have atail:=a.trans (mul_le_mul (one k le_rfl) (bb true) (budget_nonneg _ n) t0)
  exact (add_le_add pt atail).trans_eq (by dsimp [B,T];ring)

theorem forced_normalized (n : ℕ) (np : 0<n) (hb : ThirdLayer.Site→ThirdLayer.Site→Bool) (a : Axis) :
    let A:=reflectedPairs (grid n) hb a
    (∑e∈A,∑f∈A,cost (times (oldPoly e.2) (oldPoly f.2)) n)/(n:ℚ)^2≤18 := by
  intro A
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have n0 : (0:ℚ)<n := by exact_mod_cast np
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) hb a).trans (grid_card n)
  have off : ((A.card-1:ℕ):ℚ)≤(n:ℚ)^2 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans sz
  have rep : 2/(n:ℚ)+7/(n:ℚ)^2≤9 := by
    have h : (1:ℚ)≤(n:ℚ)^2 := one_le_pow₀ n1
    linarith only [(div_le_self (by norm_num : (0:ℚ)≤2) n1),(div_le_self (by norm_num : (0:ℚ)≤7) h)]
  have coeff : (n:ℚ)^2*(2/(n:ℚ)+1/(n:ℚ)^2)^2≤9 := by
    have h : (n:ℚ)^2*(2/(n:ℚ)+1/(n:ℚ)^2)^2=(2+1/(n:ℚ))^2 := by field_simp
    rw [h]
    exact (pow_le_pow_left₀ (by positivity) (show 2+1/(n:ℚ)≤3 by linarith only [div_le_self (by norm_num : (0:ℚ)≤1) n1]) 2).trans_eq (by norm_num)
  rw [old_pair_sum]
  apply (div_le_iff₀ (sq_pos_of_pos n0)).mpr
  have lo:=mul_le_mul sz rep (by positivity) (by norm_num)
  have hi:=mul_le_mul sz ((mul_le_mul_of_nonneg_right off (sq_nonneg _)).trans coeff) (by positivity) (by norm_num)
  linarith only [lo,hi]

/-- After summing both mandatory old labels, all root positions, all
retained responses and all ordinary queries through order k, the Section 3
source error has the manuscript's exponential dependence, with no power
of the grid side lost in the normalization. -/
theorem normalized_source_budget {n : ℕ} (np : 0<n) (m : Model) (dm : m.dirs=inventory (R n))
    (a : Axis) (b : Direction) (k : ℕ) (D : ℚ) (d1 : 1≤D)
    (den : ∀p∈grid n,|(2*m.G p)⁻¹|≤D) (responses : ∀p∈grid n,∀v∈m.dirs,∀r,|m.response v p r false none|≤D)
    (lengths : ∀p,∀v∈m.dirs,((grid n).filter (fun x=>aligned v p x=true)).card≤n) :
    let A:=reflectedPairs (grid n) m.heavy a
    (∑e∈A,∑f∈A,(cost (cutoffPair m n b k e f) n+cost (nextPair m n b k e f) n))/(n:ℚ)^2≤
      18*((k:ℚ)+1)*(orderFactor m k)^k*(10^9*D)^16 := by
  intro A
  let C:=((k:ℚ)+1)*(orderFactor m k)^k*(10^9*D)^16
  have zero : 0≤C := by dsimp [C,orderFactor];positivity
  have h:=Finset.sum_le_sum (s:=A) (fun e he=>Finset.sum_le_sum (s:=A) (fun f hf=>
    pair_source_cost np m dm e f b k D d1 ((mem_pairs ..).1 he).1 ((mem_pairs ..).1 hf).1 den responses lengths))
  change _≤∑e∈A,∑f∈A,C*cost (times (oldPoly e.2) (oldPoly f.2)) n at h
  simp_rw [←Finset.mul_sum] at h
  have reduced:=div_le_div_of_nonneg_right h (sq_nonneg (n:ℚ))
  rw [mul_div_assoc] at reduced
  apply reduced.trans ((mul_le_mul_of_nonneg_left (forced_normalized n np m.heavy a) zero).trans_eq ?_)
  dsimp [C];ring

end
end NoFourCircle.ThirdLayer.SquareReference
