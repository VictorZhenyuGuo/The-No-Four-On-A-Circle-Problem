import NoFourOnACircleV3_2_ThirdHistory
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale
open SecondMatching TwoColourPopulation RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 650000

namespace History
variable {n : ℕ} (h : History n)
theorem evaluate {n : ℕ} (h : History n) (w : Window n) (hn : 1≤n) (Q : List (Site n)) (co : h.G.CodegreeCap (codeLimit n)) :
    (h.layer w hn).average (occurs Q)=h.tree.expect (fun ys=>fibre h.G ys Q h.passes (kernel w hn h.old h.D co h.lower h.upper)) := by
  rw [layer,dif_pos co,bind_average,sampled_average]
  congr 1;funext ys
  exact branch_event h.G ys Q h.passes (kernel w hn h.old h.D co h.lower h.upper)

theorem law {n : ℕ} (h : History n) (w : Window n) (hn : 1≤n) (Q : List (Site n))
    (co : h.G.CodegreeCap (codeLimit n)) (mat : h.G.IsMatching Q) (ne : Q≠[]) (ins : ∀p∈Q,p∈h.base)
    (size : Q.length≤(B n)^10001) :
    let S:=intensity n h.D
    let eps:=NibbleScale.scale (B n) (-51000)
    let mass:=Nibble.product (Q.map h.coin)
    let prob:=(h.layer w hn).average (occurs Q)
    (1-eps)*S^Q.length*(mass-h.failure)≤prob ∧ prob≤(1+eps)*S^Q.length*mass := by
  have big : (1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have := w.base;omega)
  have ep : 0≤NibbleScale.scale (B n) (-51000) ∧ NibbleScale.scale (B n) (-51000)≤1 :=
    ⟨(zpow_pos (zero_lt_one.trans big) _).le,(zpow_lt_one_of_neg₀ big (by decide : (-51000:ℤ)<0)).le⟩
  have a:=checked_thinning h.G h.base Q h.nd mat ne ins h.coin h.valid h.passes
    (kernel w hn h.old h.D co h.lower h.upper) _ _ _ (intensity_bounds w hn h.old h.D co h.lower h.upper).1 ep size
    (uniform w hn h.old h.D co h.lower h.upper)
  dsimp only;rw [h.evaluate w hn Q co];exact a

theorem zero {n : ℕ} (h : History n) (w : Window n) (hn : 1≤n) (Q : List (Site n))
    (nd : Q.Nodup) (ne : Q≠[]) (bad : ¬(h.G.CodegreeCap (codeLimit n) ∧ h.G.IsMatching Q ∧ ∀p∈Q,p∈h.base)) :
    (h.layer w hn).average (occurs Q)=0 := by
  by_cases co : h.G.CodegreeCap (codeLimit n)
  · rw [h.evaluate w hn Q co]
    exact sampler_zero h.G h.base Q h.passes (kernel w hn h.old h.D co h.lower h.upper) h.coin h.valid ne nd
      (fun both=>bad ⟨co,both⟩)
  · rw [layer,dif_neg co,single_average];cases Q <;> simp_all [occurs]

theorem upper_spread (w : Window n) (hn : 1≤n) (Q : List (Site n)) (nd : Q.Nodup) (size : Q.length≤(B n)^10001) :
    (h.layer w hn).average (occurs Q)≤2*(1/(n:ℚ))^Q.length*(Q.map h.raw).prod := by
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n by omega)
  have prodpos (xs : List (Site n)) : 0≤(xs.map h.raw).prod:=by
    induction xs with | nil=>norm_num | cons p xs ih=>exact mul_nonneg (h.bound p).1 ih
  by_cases ne:Q=[]
  · subst Q;simp [occurs,Population.average,Population.total]
  by_cases good:h.G.CodegreeCap (codeLimit n) ∧ h.G.IsMatching Q ∧ ∀p∈Q,p∈h.base
  · let S:=intensity n h.D
    have L:=h.law w hn Q good.1 good.2.1 ne good.2.2 size
    have I:=intensity_bounds w hn h.old h.D good.1 h.lower h.upper
    have scaled : S/h.W≤1/n:=by
      apply (div_le_div_iff₀ h.wp np).mpr
      have H : h.D*S≤1:=by exact_mod_cast (I.2.2.trans (sub_le_self 1 (by positivity)))
      have a: h.D*S=(1+h.σ)*((n:ℚ)*S)/h.W:=by dsimp [D,D₃];ring
      rw [a] at H
      have b:=(div_le_one h.wp).mp H
      nlinarith only [b,mul_nonneg h.slack.1 (mul_nonneg np.le I.1)]
    have b:=(ThirdClipping.bounds h.G h.base h.raw h.cap (fun p=>(h.bound p).1) h.posCap).1
    have prod (xs : List (Site n)) :
        S^xs.length*Nibble.product (xs.map h.coin)≤(1/(n:ℚ))^xs.length*(xs.map h.raw).prod := by
      induction xs with
      | nil => simp [Nibble.product]
      | cons x xs ih =>
        have px : S*h.coin x≤(1/n)*h.raw x:=by
          change S*(h.newWeight x/h.W)≤_
          rw [show S*(h.newWeight x/h.W)=(S/h.W)*h.newWeight x by ring]
          exact mul_le_mul scaled (b x).2 (b x).1 (by positivity)
        simp only [List.length_cons,List.map_cons,List.prod_cons,Nibble.product,pow_succ]
        calc
          _=S*h.coin x*(S^xs.length*Nibble.product (xs.map h.coin)):=by ring
          _≤_:= (mul_le_mul_of_nonneg_left ih (mul_nonneg I.1 (h.valid x).1)).trans
            (mul_le_mul_of_nonneg_right px (mul_nonneg (pow_nonneg (by positivity) _) (prodpos xs)))
          _=_:=by ring
    have big : (1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have :=w.base;omega)
    have eps:= (zpow_lt_one_of_neg₀ big (show (-51000:ℤ)<0 by decide)).le
    have epspos : 0≤NibbleScale.scale (B n) (-51000):=(zpow_pos (zero_lt_one.trans big) _).le
    apply L.2.trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (prod Q) (by linarith only [epspos])).trans
      (by rw [mul_assoc];apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (by positivity) _) (prodpos Q));change 1+(B n:ℚ)^(-51000:ℤ)≤2;linarith)
  · rw [h.zero w hn Q nd ne good]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by positivity) _)) (prodpos Q)

end History
end
end NoFourCircle.ThirdGraph
