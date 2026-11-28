import NoFourOnACircleV3_2_CenterGap
import NoFourOnACircleV3_2_TailRate
import NoFourOnACircleV3_2_ClippingProbability

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance JointPattern JointPattern.Grid
open JointPattern.Codegree JointPattern.History OldHistoryClipping PaperPattern PaperPattern.Rejection PaperScale
noncomputable section

def gapAt (n : ℕ) (σ : ℚ) := (n:ℚ)*σ/(8*(R n:ℚ)^2)

theorem empty_code {n : ℕ} (hn : 1≤n) : (G₂ n ∅).CodegreeCap (codeLimit n) := by
  classical
  by_contra bad
  obtain ⟨a,_,h⟩:=SecondGeometry.failed_codegree (r:=R n) hn ∅ bad
  have inactive (U : Finset GridPoint) (need : GridPoint→Finset GridPoint)
      (ne : ∀u∈U,(need u).Nonempty) : active U need ∅=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx;obtain ⟨hx,s⟩:= Finset.mem_filter.mp hx
    exact (ne x hx).ne_empty (Finset.subset_empty.mp s)
  have z : count n ∅ a=0 := by
    cases a with
    | lineAxis line ax =>
      change (active (oneRoots n line ax) (mirror n ax) ∅).card=0
      rw [inactive (oneRoots n line ax) (mirror n ax) (fun _ h=>(Finset.mem_filter.mp h).2),Finset.card_empty]
    | twoAxes a b =>
      change (active (twoRoots n a b) (fun p=>mirror n a p∪mirror n b p) ∅).card=0
      rw [inactive (twoRoots n a b) (fun p=>mirror n a p∪mirror n b p) (fun p h=>
        have z : (mirror n a p).Nonempty∧(mirror n b p).Nonempty:=(Finset.mem_filter.mp h).2
        z.1.mono Finset.subset_union_left),Finset.card_empty]
  simp [z] at h
  exact (Real.rpow_nonneg (by positivity) _).not_gt h

theorem sampler_scalars {n : ℕ} (w : Window n) (hn : 1≤n) (H μ σ : ℚ) (hp : 2<H) (sp : 0<σ) (s1 : σ≤1)
    (ml : 0≤μ) (nm : (n:ℚ)*μ≤1) (dl : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ))
    (small : centerError (dirs (R n)) H ≤ gapAt n σ) :
    μ≤1 ∧ μ*H≤1 ∧ (D₂ n H σ:ℝ)≤2*n ∧ 0<gapAt n σ ∧
      (∀i : Dir (R n), W H≤(1+σ)*coeff (R n) (slot 1 i)*n) ∧
      (∀i : Role (R n), centerError (dirs (R n)) H+gapAt n σ≤σ*(coeff (R n) i*n)) := by
  let r := R n
  have nr : (1:ℚ)≤n := by exact_mod_cast hn
  have nn : (0:ℚ)<n := by linarith
  have rz : (0:ℚ)<r := by dsimp only [r];exact_mod_cast w.positiveR
  have nn' : (1:ℝ)≤n := by exact_mod_cast hn
  have wp : 0<W H := pow_pos (by linarith) _
  have hW : 3*H≤W H ∧ 3≤W H := by
    have hh : H*H≤(1+H)^2 := by nlinarith
    have ph : (1+H)≥1 := by linarith
    have big := pow_le_pow_right₀ ph (show 2≤4 by decide)
    constructor <;> nlinarith only [sq_nonneg (H-1),hp,big]
  have D : (1:ℚ)≤D₂ n H σ := by
    have a:= (Real.one_le_rpow nn' (by norm_num:0≤(98/100:ℝ))).trans dl
    exact_mod_cast a
  have nh : H≤n := by
    have big:=(le_div_iff₀ wp).mp D
    nlinarith only [big,hW.1,mul_nonneg (sub_nonneg.mpr s1) nn.le]
  have gpos : 0<gapAt n σ := by unfold gapAt;exact div_pos (mul_pos nn sp) (by positivity)
  have gbound (i : Role r) : 2*gapAt n σ≤σ*(coeff r i*n) := by
    have floor : 1/(2*(r:ℚ))^2≤coeff r i := by
      apply (Rat.cast_le (K:=ℝ)).mp
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,coeff_cast] using (type_range w.positiveR i).1
    have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right floor nn.le) sp.le
    calc 2*gapAt n σ = σ*(1/(2*(r:ℚ))^2*n) := by unfold gapAt;change 2*((n:ℚ)*σ/(8*(r:ℚ)^2))=_;ring
         _ ≤ _ := h
  have wcenter : W H≤centerError (dirs r) H := by
    have ph : 1+H≤2*H := by linarith
    have a:=pow_le_pow_left₀ (by linarith:0≤1+H) ph 4
    have b:=pow_le_pow_right₀ (by linarith:1≤H) (show 4≤5 by decide)
    have c : 0≤((dirs r).length:ℚ)*H^5 := mul_nonneg (Nat.cast_nonneg _) (by positivity)
    unfold centerError
    linarith only [a,b,c,pow_nonneg (show 0≤H by linarith) 5]
  refine ⟨?_,?_,?_,gpos,?_,?_⟩
  · nlinarith only [nm,mul_nonneg (sub_nonneg.mpr nr) ml]
  · exact (mul_le_mul_of_nonneg_left nh ml).trans (by simpa [mul_comm] using nm)
  · have up : D₂ n H σ≤2*(n:ℚ) := (div_le_iff₀ wp).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hW.2) nn.le,mul_nonneg (sub_nonneg.mpr s1) nn.le,nn.le])
    exact_mod_cast up
  · intro i
    have c := gbound (slot 1 i)
    have pos : 0≤coeff r (slot 1 i)*n := by
      by_contra! no
      have z:=mul_nonpos_of_nonneg_of_nonpos sp.le no.le
      linarith
    linarith only [small,c,gpos,wcenter,pos]
  · intro i
    linarith only [small,gbound i]
end
end NoFourCircle.SecondGraph
