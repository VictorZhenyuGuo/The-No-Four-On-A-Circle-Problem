import NoFourOnACircleV3_3_HostThirdModel

/-! # Unwrapped projection mass for the actual perforated lines

The separation estimate concerns original geometric reflection labels.
It applies to both the uniform displacement and its convolution, by
conditioning on the first displacement.  No uniform spacing of the host
sites is assumed.
-/
namespace NoFourCircle.HostThird
open CyclicProjection MaskProjection FractionalClipping
open HostRanks HostKernel RootTestVariance SpecialRanks JointPattern.Grid
noncomputable section
open scoped BigOperators

/-- The unwrapped mass for a mixture of translations of the rank band. -/
def unwrappedMixture {Ω : Type} (F : MaskProjection.Fiber) (H : ℚ)
    (xs : List Ω) (w : Ω → ℚ) (shift : Ω → ℤ) : ℚ :=
  (F.N : ℚ) * total xs (fun o =>
    w o * (shiftedHits F (shift o) (halfBand F.N H) : ℚ) / width (halfBand F.N H))

theorem unwrapped_mixture_bound {Ω : Type} (F : MaskProjection.Fiber) {H : ℚ} (hh : 2 < H)
    (xs : List Ω) (w : Ω → ℚ) (shift : Ω → ℤ)
    (nonnegative : ∀ o ∈ xs, 0 ≤ w o) (mass : total xs w = 1) :
    unwrappedMixture F H xs w shift ≤ (F.N : ℚ)/2 + H/2 := by
  have bound := shifted_mixture_bound xs w shift F (halfBand F.N H) nonnegative mass
  have scale := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg F.N : (0:ℚ) ≤ F.N)
  have widthpos : (0:ℚ) < width (halfBand F.N H) := by unfold width; positivity
  have cap : (F.N : ℚ) / width (halfBand F.N H) ≤ H :=
    (div_le_iff₀ widthpos).mpr (halfBand_spec F.N H hh.le).2.2
  unfold unwrappedMixture
  have eq : (F.N : ℚ) * (1 + 1 / width (halfBand F.N H)) =
      F.N + (F.N : ℚ) / width (halfBand F.N H) := by ring
  rw [eq] at scale
  linarith

def displacements (l : ℕ) : List ℤ := (List.range (2*l+1)).map (fun (i : ℕ) => (i:ℤ)-l)

theorem displacements_mass (l : ℕ) :
    total (displacements l) (fun _ => 1 / width l) = 1 := by
  have wp : width l ≠ 0 := by unfold width; positivity
  have constant (ys : List ℤ) : total ys (fun _ => 1 / width l) =
      (ys.length : ℚ) * (1 / width l) := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at *
      linarith
  rw [constant]
  have size : (displacements l).length = 2*l+1 := by simp [displacements]
  rw [size]
  push_cast
  change (2*(l:ℚ)+1) * (1/width l) = 1
  change width l * (1/width l) = 1
  field_simp

def singleUnwrapped (F : MaskProjection.Fiber) (H : ℚ) : ℚ :=
  unwrappedMixture F H [()] (fun _ => 1) (fun _ => 0)

def doubleUnwrapped (F : MaskProjection.Fiber) (H : ℚ) : ℚ :=
  unwrappedMixture F H (displacements (halfBand F.N H))
    (fun _ => 1 / width (halfBand F.N H)) id

theorem single_unwrapped_bound (F : MaskProjection.Fiber) {H : ℚ} (hh : 2 < H) :
    singleUnwrapped F H ≤ (F.N : ℚ)/2 + H/2 :=
  unwrapped_mixture_bound F hh [()] (fun _ => 1) (fun _ => 0)
    (by intros; norm_num) (by simp [total])

theorem double_unwrapped_bound (F : MaskProjection.Fiber) {H : ℚ} (hh : 2 < H) :
    doubleUnwrapped F H ≤ (F.N : ℚ)/2 + H/2 :=
  unwrapped_mixture_bound F hh _ _ _
    (by intros; unfold width; positivity) (displacements_mass _)

/-- Actual geometric no-wrap masses on a populated host line. -/
theorem geometric_unwrapped_bounds (n : ℕ) (host : Finset GridPoint) (e : Key)
    (base : GridPoint) (board : base ∈ squarePoints n) (s : ℤ) {H : ℚ} (hh : 2 < H) :
    singleUnwrapped (HostRanks.fiber n host e base board s) H ≤
        ((line n host (dir e) base).length : ℚ)/2 + H/2 ∧
    doubleUnwrapped (HostRanks.fiber n host e base board s) H ≤
        ((line n host (dir e) base).length : ℚ)/2 + H/2 :=
  ⟨single_unwrapped_bound _ hh, double_unwrapped_bound _ hh⟩

/-- The two coefficients of fU+a on a line.  Their sum is independent
of its local density, while the convolution coefficient stays nonnegative. -/
theorem combined_unwrapped_bound (F : MaskProjection.Fiber) {H f α β frac : ℚ}
    (hh : 2 < H) (fz : 0 ≤ f) (az : 0 ≤ α) (_a1 : α ≤ 1)
    (bz : 0 ≤ β) (b1 : β ≤ 1) (lz : 0 ≤ frac) (l1 : frac ≤ 1) :
    (f*(α+β-α*β*frac)+α*β) * singleUnwrapped F H +
        (f*α*β*frac) * doubleUnwrapped F H ≤
      (f*(α+β)+α*β) * ((F.N:ℚ)/2+H/2) := by
  have bl := mul_le_mul b1 l1 lz (by norm_num : (0:ℚ) ≤ 1)
  have al := mul_le_mul_of_nonneg_left bl az
  have first : 0 ≤ f*(α+β-α*β*frac)+α*β := by
    have old : 0 ≤ α+β-α*β*frac := by nlinarith
    positivity
  have second : 0 ≤ f*α*β*frac := by positivity
  have left := mul_le_mul_of_nonneg_left (single_unwrapped_bound F hh) first
  have right := mul_le_mul_of_nonneg_left (double_unwrapped_bound F hh) second
  calc
    _ ≤ (f*(α+β-α*β*frac)+α*β) * ((F.N:ℚ)/2+H/2) +
        (f*α*β*frac) * ((F.N:ℚ)/2+H/2) := add_le_add left right
    _ = _ := by ring

end
end NoFourCircle.HostThird
