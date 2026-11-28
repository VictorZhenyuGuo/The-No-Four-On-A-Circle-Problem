import NoFourOnACircleV3_2_SamplerScalars
namespace NoFourCircle.SecondGraph
open PaperScale FirstDirections FirstLineGraph

theorem beta_upper {n : ℕ} (w : Window n) (hn : 1≤n) (H σ : ℚ) (hp : 2<H) (sp : 0≤σ)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) :
    let S:=secondScale n H σ
    let β:=(n:ℚ)*S/W H
    0≤S ∧ 0≤β ∧ (β:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ) := by
  let S:=secondScale n H σ
  let β:=(n:ℚ)*S/W H
  obtain ⟨s0,_,b⟩:=actual_intensity w ∅ _ (code_monotone hn _ (empty_code hn)) lo hi
  change 0≤S at s0
  change _*(S:ℝ)≤_ at b
  have pos : 0≤β := div_nonneg (mul_nonneg (Nat.cast_nonneg _) s0) (pow_nonneg (by linarith) _)
  have id : (D₂ n H σ:ℝ)*(S:ℝ)=(1+2*(σ:ℝ))*(β:ℝ) := by
    dsimp [D₂,β];push_cast;ring
  rw [id] at b
  have prod:=mul_nonneg (show (0:ℝ)≤σ by exact_mod_cast sp) ((Rat.cast_nonneg (K:=ℝ)).mpr pos)
  exact ⟨s0,pos,by linarith only [prod,b]⟩

theorem beta_lower {n : ℕ} (w : Window n) (hn : 1≤n) (H σ : ℚ) (hp : 2<H) (sp : 0≤σ)
    (su : (σ:ℝ)≤2*(n:ℝ)^(-(1/20):ℝ)) (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ))
    (hi : (D₂ n H σ:ℝ)≤2*n) :
    1-16*(n:ℝ)^(-(1/100000):ℝ)≤((n:ℚ)*secondScale n H σ/W H:ℝ) := by
  let S:=secondScale n H σ
  let β:=(n:ℚ)*S/W H
  have x:=beta_upper w hn H σ hp sp lo hi
  have top := x.2.2
  change (β:ℝ)≤_ at top
  have v0:=Real.rpow_nonneg (show 0≤(n:ℝ) by positivity) (-(1/100000):ℝ)
  have bu : (β:ℝ)≤1 := by linarith only [top,v0]
  obtain ⟨_,bot,_⟩:=actual_intensity w ∅ _ (code_monotone hn _ (empty_code hn)) lo hi
  change _≤(D₂ n H σ:ℝ)*(S:ℝ) at bot
  have id : (D₂ n H σ:ℝ)*(S:ℝ)=(1+2*(σ:ℝ))*(β:ℝ) := by dsimp [D₂,β];push_cast;ring
  rw [id] at bot
  have order:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn) (by norm_num : (-(1/20):ℝ)≤ -(1/100000))
  have bound:=mul_le_mul_of_nonneg_left bu ((Rat.cast_nonneg (K:=ℝ)).mpr sp)
  have f : 1-16*(n:ℝ)^(-(1/100000):ℝ)≤(β:ℝ) := by linarith only [order,su,bot,bound]
  simpa only [β,S,Rat.cast_div,Rat.cast_mul] using f

end NoFourCircle.SecondGraph
