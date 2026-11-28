import NoFourOnACircleV3_2_RationalBandwidth
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Extending finite rational inequalities to the real unit square -/
namespace NoFourCircle.RealIntervalDensity

/-- Continuous inequalities on the closed unit square are determined by
rational parameter values, including both boundary endpoints. -/
theorem le_of_rat_unit_square (f : ℝ → ℝ → ℝ) (C : ℝ)
    (cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (rat : ∀ a b : ℚ, 0≤a → a≤1 → 0≤b → b≤1 → f (a:ℝ) (b:ℝ)≤C)
    (a b : ℝ) (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) :
    f a b≤C := by
  let clip : ℝ → ℝ := fun x => max 0 (min 1 x)
  have cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have closed : IsClosed {p : ℝ × ℝ | f (clip p.1) (clip p.2)≤C} :=
    isClosed_le (cont.comp ((cc.comp continuous_fst).prodMk (cc.comp continuous_snd))) continuous_const
  have all (x y : ℚ) : f (clip (x:ℝ)) (clip (y:ℝ))≤C := by
    have q (x : ℚ) : 0≤max 0 (min 1 x) ∧ max 0 (min 1 x)≤1 :=
      ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
    have h := rat (max 0 (min 1 x)) (max 0 (min 1 y)) (q x).1 (q x).2 (q y).1 (q y).2
    simpa only [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,clip] using h
  have h : f (clip a) (clip b)≤C :=
    Rat.denseRange_cast.induction_on₂ closed all a b
  simpa only [clip,min_eq_right a1,max_eq_right a0,min_eq_right b1,max_eq_right b0] using h

/-- Pair-valued interface for finite-kernel parameter inequalities. -/
theorem rational_box_le (f : ℝ × ℝ → ℝ) (C : ℝ)
    (cont : Continuous f)
    (rat : ∀ a b : ℚ, (0≤a ∧ a≤1) → (0≤b ∧ b≤1) → f ((a:ℝ),(b:ℝ))≤C)
    (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) : f (a,b)≤C := by
  exact le_of_rat_unit_square (fun x y => f (x,y)) C cont
    (fun x y x0 x1 y0 y1 => rat x y ⟨x0,x1⟩ ⟨y0,y1⟩) a b ha.1 ha.2 hb.1 hb.2

end NoFourCircle.RealIntervalDensity
