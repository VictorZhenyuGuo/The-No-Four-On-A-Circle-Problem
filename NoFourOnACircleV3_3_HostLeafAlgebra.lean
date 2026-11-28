import NoFourOnACircleV3_3_HostPhysicalLeafAxes
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
noncomputable section
attribute [local instance] Classical.propDecidable

def sumLeaves {r n host p q U V} (F : @Table r n host p q U V) (cost : Finset Axis→ℝ) : List (Selector r)→List Axis→ℝ
  | [],A=>cost A.toFinset
  | s::T,A=>sumLeaves F cost T A+sumLeaves F cost T (A++selectedAxes F s)

theorem leaf_error_sum {r n host p q U V} (F : @Table r n host p q U V) (T : List (Selector r)) (A : List Axis)
    (f g : Finset Axis→ℚ) (cost : Finset Axis→ℝ)
    (b : ∀C∈leaves F T A,((|f C-g C|:ℚ):ℝ)≤cost C) :
    ((|signedLeaves F f T A-signedLeaves F g T A|:ℚ):ℝ)≤sumLeaves F cost T A := by
  induction T generalizing A with
  | nil => exact b _ (Finset.mem_singleton_self _)
  | cons s T ih =>
    have h₁:=ih A (fun C h=>b C (Finset.mem_union_left _ h))
    have h₂:=ih (A++selectedAxes F s) (fun C h=>b C (Finset.mem_union_right _ h))
    simp only [signedLeaves,sumLeaves]
    rw [show ∀a b c d:ℚ,a-b-(c-d)=(a-c)+(-(b-d)) by intros;ring]
    exact ((Rat.cast_le (K:=ℝ)).mpr (abs_add_le ..)).trans (by rw [Rat.cast_add,abs_neg];exact add_le_add h₁ h₂)

theorem leaf_linear {r n host p q U V} (F : @Table r n host p q U V) (T : List (Selector r)) (A : List Axis)
    (v : Finset Axis→ℚ) (g : ℚ) : signedLeaves F (fun C=>g*v C) T A=g*signedLeaves F v T A := by
  induction T generalizing A with
  | nil =>rfl
  | cons s T ih =>rw [signedLeaves,signedLeaves,ih,ih,mul_sub]


end
end NoFourCircle.ThirdLayer.HostMergedRootLines
