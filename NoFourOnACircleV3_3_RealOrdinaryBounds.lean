import NoFourOnACircleV3_3_PaperOrdinaryBounds
import NoFourOnACircleV3_3_RealIntervalDensity

/-! # Ordinary reflection estimates for arbitrary real intensities -/
namespace NoFourCircle.RealOrdinaryBounds
open RootTestGeometry AxisAssignments FirstLineGraph ReflectionCount
open ThirdLayer ThirdLayer.SquareReference TwoColourPopulation FirstDirections FirstSource
open PaperScale JointPattern.Grid SecondGeometry SecondGraph RowConditional
open ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-- The geometric reflected-pair density, with its literal real normalization. -/
def pairDensity (n : ℕ) (d : GridPoint) (c : ℤ) : ℝ :=
  ((pairs n d c).length:ℝ)/(n:ℝ)^2

theorem pair_density (n : ℕ) (d : GridPoint) (c : ℤ) (np : 0<n)
    (prim : Int.gcd d.x d.y=1) (ordinary : 2≤LightTrapezoid.height d.x d.y) :
    pairDensity n d c≤1/(OrdinaryAxis.index d.x d.y:ℝ)+1/n := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (PaperOrdinaryBounds.pair_density n d c np prim ordinary)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] at h
  exact h

theorem density_height (n : ℕ) (d : GridPoint) (c : ℤ) (np : 0<n)
    (prim : Int.gcd d.x d.y=1) (ordinary : 2≤LightTrapezoid.height d.x d.y) :
    pairDensity n d c≤1/(OrdinaryAxis.index d.x d.y:ℝ)+1/n ∧
    1/(OrdinaryAxis.index d.x d.y:ℝ)+1/n≤2/(LightTrapezoid.height d.x d.y:ℝ)^2+1/n := by
  refine ⟨pair_density n d c np prim ordinary,?_⟩
  have vi := OrdinaryAxis.index_height d.x d.y
  have vp := OrdinaryAxis.index_at_least_five d.x d.y prim ordinary
  have hp : (0:ℝ)<LightTrapezoid.height d.x d.y := by exact_mod_cast (show 0<LightTrapezoid.height d.x d.y by omega)
  have ip : (0:ℝ)<OrdinaryAxis.index d.x d.y := by exact_mod_cast (show 0<OrdinaryAxis.index d.x d.y by omega)
  have num : (LightTrapezoid.height d.x d.y:ℝ)^2≤2*(OrdinaryAxis.index d.x d.y:ℝ) := by exact_mod_cast vi
  have inv : 1/(OrdinaryAxis.index d.x d.y:ℝ)≤2/(LightTrapezoid.height d.x d.y:ℝ)^2 := by
    apply (div_le_div_iff₀ ip (sq_pos_of_pos hp)).mpr
    simpa using num
  linarith only [inv]

theorem index_two (d : GridPoint) (prim : Int.gcd d.x d.y=1)
    (ht : LightTrapezoid.height d.x d.y=2) : OrdinaryAxis.index d.x d.y=5 :=
  PaperOrdinaryBounds.index_two prim ht

/-- The local factor estimate is independent of whether either intensity is rational. -/
theorem factors (n : ℕ) (s α β : ℝ) (s0 : 0≤s) (cap : s≤1/10+1/n)
    (ha : 0≤α ∧ α≤1) (hb : 0≤β ∧ β≤1) :
    9/10-1/(n:ℝ)≤1-α^2*β*s ∧ 9/10-1/(n:ℝ)≤1-α*β^2*s := by
  have a : α^2*β≤1 := by
    simpa using mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 2) hb.2 hb.1 (by norm_num : (0:ℝ)≤1^2)
  have b : α*β^2≤1 := by
    simpa using mul_le_mul ha.2 (pow_le_pow_left₀ hb.1 hb.2 2) (sq_nonneg β) (by norm_num : (0:ℝ)≤1)
  have ac := mul_le_mul_of_nonneg_right a s0
  have bc := mul_le_mul_of_nonneg_right b s0
  constructor <;> linarith only [cap,ac,bc]

/-- This is the geometric s_d(p), with arbitrary real α and β in the factors. -/
theorem actual_factors {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈grid n) (mem : d∈inventory (R n)) (ordinary : special d=false)
    (α β : ℝ) (ha : 0≤α ∧ α≤1) (hb : 0≤β ∧ β≤1) :
    9/10-1/(n:ℝ)≤1-α^2*β*(ordinaryDensity (model E) d p:ℝ) ∧
    9/10-1/(n:ℝ)≤1-α*β^2*(ordinaryDensity (model E) d p:ℝ) := by
  apply factors n _ α β _ _ ha hb
  · exact_mod_cast (local_ordinary E p d hp mem ordinary).1
  · have h := (Rat.cast_le (K:=ℝ)).mpr (PaperOrdinaryBounds.ordinary_density_tenth E p d hp mem ordinary)
    norm_num only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] at h
    exact h

/-- Direct real finite product defining G for arbitrary real intensities. -/
def denominator (m : Model) (p : ThirdLayer.Site) (α β : ℝ) : ℝ :=
  (m.dirs.map (fun d => if special d then 1 else
    (1-α^2*β*(ordinaryDensity m d p:ℝ))*(1-α*β^2*(ordinaryDensity m d p:ℝ)))).prod

private theorem nibble_product (xs : List ℚ) : Nibble.product xs=xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Nibble.product,ih]

private theorem denominator_cast (m : Model) (p : ThirdLayer.Site) (a b : ℚ) :
    denominator m p a b = (({m with first:=a,second:=b}.G p:ℚ):ℝ) := by
  unfold denominator Model.G
  rw [nibble_product]
  simp only [Rat.cast_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  cases sp : special d <;>
    simp [sp,ordinaryDensity,Model.line,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]

private theorem continuous_denominator (m : Model) (p : ThirdLayer.Site) :
    Continuous (fun x : ℝ×ℝ => denominator m p x.1 x.2) := by
  unfold denominator
  apply continuous_list_prod
  intro d _
  split
  · exact continuous_const
  · fun_prop

/-- A uniform positive denominator for every real pair of intensities in [0,1]. -/
theorem denominator_bound (m : Model) (p : ThirdLayer.Site) (L : ℕ)
    (range : ∀d∈m.dirs,special d=false → 0≤ordinaryDensity m d p ∧ 2*ordinaryDensity m d p≤1)
    (budget : ((m.dirs.filter (fun d=> !special d)).map (fun d=>ordinaryDensity m d p)).sum≤(L:ℚ))
    (α β : ℝ) (ha : 0≤α ∧ α≤1) (hb : 0≤β ∧ β≤1) :
    1≤denominator m p α β*(2:ℝ)^(8*L) := by
  have cont : Continuous (fun x : ℝ×ℝ => -denominator m p x.1 x.2*(2:ℝ)^(8*L)) :=
    (continuous_denominator m p).neg.mul continuous_const
  have rational (a b : ℚ) (aa : 0≤a ∧ a≤1) (bb : 0≤b ∧ b≤1) :
      -denominator m p a b*(2:ℝ)^(8*L)≤ -1 := by
    have h := (ordinary_denominator_lower {m with first:=a,second:=b} p L aa bb range budget).1
    have cast : 1≤(({m with first:=a,second:=b}.G p:ℚ):ℝ)*(2:ℝ)^(8*L) := by exact_mod_cast h
    rw [←denominator_cast] at cast
    linarith only [cast]
  have h := RealIntervalDensity.rational_box_le _ (-1) cont rational α β ha hb
  linarith only [h]

theorem denominator_inverse (m : Model) (p : ThirdLayer.Site) (L : ℕ)
    (range : ∀d∈m.dirs,special d=false → 0≤ordinaryDensity m d p ∧ 2*ordinaryDensity m d p≤1)
    (budget : ((m.dirs.filter (fun d=> !special d)).map (fun d=>ordinaryDensity m d p)).sum≤(L:ℚ))
    (α β : ℝ) (ha : 0≤α ∧ α≤1) (hb : 0≤β ∧ β≤1) :
    0<denominator m p α β ∧ (denominator m p α β)⁻¹≤(2:ℝ)^(8*L) := by
  have bound := denominator_bound m p L range budget α β ha hb
  have pos : 0<denominator m p α β :=
    pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one bound) (by positivity)
  refine ⟨pos,?_⟩
  rw [inv_eq_one_div]
  apply (div_le_iff₀ pos).mpr
  simpa only [mul_comm] using bound

theorem actual_denominator_inverse {c n} (E : Construction c n) (p : ThirdLayer.Site)
    (hp : p∈grid n) (α β : ℝ) (ha : 0≤α ∧ α≤1) (hb : 0≤β ∧ β≤1) :
    0<denominator (model E) p α β ∧ (denominator (model E) p α β)⁻¹≤(2:ℝ)^512 := by
  exact denominator_inverse (model E) p 64
    (fun d hd hs => ⟨(local_ordinary E p d hp hd hs).1,(local_ordinary E p d hp hd hs).2.1⟩)
    (ordinary_sum E p hp) α β ha hb

end
end NoFourCircle.RealOrdinaryBounds
