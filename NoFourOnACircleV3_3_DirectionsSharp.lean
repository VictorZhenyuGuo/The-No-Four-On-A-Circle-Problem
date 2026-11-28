import NoFourOnACircleV3_2_ThirdBudget
import Mathlib.Data.Nat.Totient

namespace NoFourCircle.FirstDirections
open FirstLineGraph
open scoped BigOperators
noncomputable section

private def residues (h : ℕ) : Finset ℕ :=
  (Finset.range h).filter (fun k => h.Coprime k)

private theorem residue_spec {h k : ℕ} (hh : 2 ≤ h) :
    k ∈ residues h ↔ 0 < k ∧ k < h ∧ Nat.gcd k h = 1 := by
  simp only [residues, Finset.mem_filter, Finset.mem_range, Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm h k]
  constructor
  · rintro ⟨hk, cop⟩
    refine ⟨?_, hk, cop⟩
    by_contra! hz
    have : k = 0 := by omega
    simp [this] at cop
    omega
  · rintro ⟨_, hk, cop⟩
    exact ⟨hk, cop⟩

private def orientations : Finset CollinearEnumeration.Orientation :=
  CollinearEnumeration.dirs.toFinset

private theorem orientation_mem (o : CollinearEnumeration.Orientation) : o ∈ orientations := by
  cases o <;> simp [orientations, CollinearEnumeration.dirs]

private theorem direction_properties {h k : ℕ} (hh : 2 ≤ h)
    (hk : k ∈ residues h) (o : CollinearEnumeration.Orientation) :
    let d := CollinearEnumeration.direction h k o
    0 < d.1 ∧ Int.gcd d.1 d.2 = 1 ∧ height d = h := by
  obtain ⟨hk₀,hk₁,hk₂⟩ := (residue_spec hh).mp hk
  have hrev : Nat.gcd h k = 1 := by rw [Nat.gcd_comm]; exact hk₂
  cases o <;> simp [CollinearEnumeration.direction, Int.gcd_eq_natAbs_gcd_natAbs,
    hrev, hk₂, height] <;> omega

private theorem direction_injective {h k k' : ℕ} (hh : 2 ≤ h)
    {o o' : CollinearEnumeration.Orientation}
    (hk : k ∈ residues h) (hk' : k' ∈ residues h)
    (he : CollinearEnumeration.direction h k o = CollinearEnumeration.direction h k' o') :
    k = k' ∧ o = o' := by
  obtain ⟨_,_,_⟩ := (residue_spec hh).mp hk
  obtain ⟨_,_,_⟩ := (residue_spec hh).mp hk'
  cases o <;> cases o' <;>
    simp only [CollinearEnumeration.direction, Prod.mk.injEq] at he <;> simp <;> omega

private theorem direction_class {a b : ℤ} {h : ℕ} (hh : 2 ≤ h) (ha : 0 < a)
    (hg : Int.gcd a b = 1) (H : height (a,b) = h) :
    ∃ k ∈ residues h, ∃ o, CollinearEnumeration.direction h k o = (a,b) := by
  have ea : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
  change Nat.gcd a.natAbs b.natAbs = 1 at hg
  change max a.natAbs b.natAbs = h at H
  have ab : a.natAbs ≠ b.natAbs := by
    intro eq; rw [eq,Nat.gcd_self] at hg; omega
  have hb : 0 < b.natAbs := by
    by_cases hz : b.natAbs = 0
    · rw [hz,Nat.gcd_zero_right] at hg; omega
    · omega
  by_cases big : b.natAbs < a.natAbs
  · have eh : a.natAbs = h := by omega
    have cop : Nat.gcd b.natAbs h = 1 := by rw [←eh,Nat.gcd_comm]; exact hg
    refine ⟨b.natAbs,(residue_spec hh).mpr ⟨hb,by omega,cop⟩,?_⟩
    rcases Int.natAbs_eq b with eb|eb
    · exact ⟨.xUp,Prod.ext (by dsimp [CollinearEnumeration.direction]; omega)
        (by dsimp [CollinearEnumeration.direction]; omega)⟩
    · exact ⟨.xDown,Prod.ext (by dsimp [CollinearEnumeration.direction]; omega)
        (by dsimp [CollinearEnumeration.direction]; omega)⟩
  · have eh : b.natAbs = h := by omega
    have cop : Nat.gcd a.natAbs h = 1 := eh ▸ hg
    refine ⟨a.natAbs,(residue_spec hh).mpr ⟨by omega,by omega,cop⟩,?_⟩
    rcases Int.natAbs_eq b with eb|eb
    · exact ⟨.yUp,Prod.ext ea (by dsimp [CollinearEnumeration.direction]; omega)⟩
    · exact ⟨.yDown,Prod.ext ea (by dsimp [CollinearEnumeration.direction]; omega)⟩

/-- The paper's exact primitive-direction count, on the actual heavy inventory. -/
theorem count_shell_totient (r h : ℕ) (hh : 2 ≤ h) (hr : h ≤ r) :
    ((heavy r).filter (fun d => height d = h)).card = 4 * Nat.totient h := by
  let keys := residues h ×ˢ orientations
  let f : ℕ × CollinearEnumeration.Orientation → ZPoint :=
    fun ko => CollinearEnumeration.direction h ko.1 ko.2
  have eq : (heavy r).filter (fun d => height d = h) = keys.image f := by
    ext d
    constructor
    · intro hd
      obtain ⟨hin,ht⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,hf,hg⟩ := Finset.mem_filter.mp hin
      have hp : 0 < d.1 := by
        rcases hf with hp|⟨hz,_⟩
        · exact hp
        · have : d.2.natAbs = 1 := by simpa [hz] using hg
          simp [height,hz,this] at ht
          omega
      obtain ⟨k,hk,o,he⟩ := direction_class hh hp hg ht
      exact Finset.mem_image.mpr ⟨(k,o),Finset.mem_product.mpr ⟨hk,orientation_mem o⟩,he⟩
    · rintro hd
      obtain ⟨⟨k,o⟩,hk,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hp,hg,ht⟩ := direction_properties hh (Finset.mem_product.mp hk).1 o
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,Or.inl hp,hg⟩,ht⟩
      exact (mem_box r _).mpr (ht ▸ hr)
  have injective : Set.InjOn f keys := by
    rintro ⟨k,o⟩ hk ⟨k',o'⟩ hk' he
    obtain ⟨e,e'⟩ := direction_injective hh (Finset.mem_product.mp hk).1
      (Finset.mem_product.mp hk').1 he
    exact Prod.ext e e'
  rw [eq,Finset.card_image_of_injOn injective,Finset.card_product]
  have oc : orientations.card = 4 := by decide
  rw [oc]
  change (Nat.totient h) * 4 = 4 * Nat.totient h
  omega

/-- The four height-one directions include the vertical representative. -/
theorem count_shell_one (r : ℕ) (hr : 1 ≤ r) :
    ((heavy r).filter (fun d => height d = 1)).card = 4 := by
  have eq : (heavy r).filter (fun d => height d = 1) =
      (heavy 1).filter (fun d => height d = 1) := by
    ext d
    simp only [Finset.mem_filter,heavy,mem_box]
    constructor
    · rintro ⟨⟨_,hf⟩,ht⟩; exact ⟨⟨by omega,hf⟩,ht⟩
    · rintro ⟨⟨_,hf⟩,ht⟩; exact ⟨⟨by omega,hf⟩,ht⟩
  rw [eq]
  decide

theorem count_shell_sharp (r h : ℕ) (hp : 0 < h) :
    ((heavy r).filter (fun d => height d = h)).card ≤ 4*h := by
  by_cases hr : h ≤ r
  · by_cases hh : h = 1
    · subst h; rw [count_shell_one r hr]
    · rw [count_shell_totient r h (by omega) hr]
      exact Nat.mul_le_mul_left 4 (Nat.totient_le h)
  · have eq : (heavy r).filter (fun d => height d = h) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hin,ht⟩ := Finset.mem_filter.mp hd
      have := (mem_box r d).mp (Finset.mem_filter.mp hin).1
      omega
    simp [eq]

private theorem height_bounds {r : ℕ} {d : ZPoint} (hd : d ∈ heavy r) :
    1 ≤ height d ∧ height d ≤ r := by
  obtain ⟨hb,hf,_⟩ := Finset.mem_filter.mp hd
  refine ⟨?_,(mem_box r d).mp hb⟩
  by_contra! hz
  have x : d.1 = 0 := Int.natAbs_eq_zero.mp (by dsimp [height] at hz; omega)
  have y : d.2 = 0 := Int.natAbs_eq_zero.mp (by dsimp [height] at hz; omega)
  simp [forward,x,y] at hf

private theorem sum_four_heights (r : ℕ) :
    ∑ h ∈ Finset.Icc 1 r, 4*h = 2*r*(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    ring

theorem heavy_card_sharp (r : ℕ) : (heavy r).card ≤ 2*r*(r+1) := by
  have into : ∀ d ∈ heavy r, height d ∈ Finset.Icc 1 r := by
    intro d hd; exact Finset.mem_Icc.mpr (height_bounds hd)
  have fiber := Finset.sum_fiberwise_of_maps_to into (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at fiber
  rw [←fiber,←sum_four_heights]
  exact Finset.sum_le_sum (fun h hh => count_shell_sharp r h (Finset.mem_Icc.mp hh).1)

theorem capacity_mass_sharp (r : ℕ) :
    ∑ d ∈ heavy r, (lineCap d + 2*axisCap d) ≤ 80*r := by
  have into : ∀ d ∈ heavy r, height d ∈ Finset.Icc 1 r := by
    intro d hd; exact Finset.mem_Icc.mpr (height_bounds hd)
  rw [←Finset.sum_fiberwise_of_maps_to into (fun d => lineCap d + 2*axisCap d)]
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 r, (80:ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have hp : (0:ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
      have h1 : (1:ℝ) ≤ h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
      calc
        _ ≤ ∑ _d ∈ (heavy r).filter (fun d => height d = h), (4/(h:ℝ)+16/(h:ℝ)^2) := by
          apply Finset.sum_le_sum; intro d hd
          have ht := (Finset.mem_filter.mp hd).2
          have l := min_le_right (1:ℝ) (4/(height d:ℝ))
          have a := min_le_right (1:ℝ) (8/(height d:ℝ)^2)
          dsimp only [lineCap,axisCap]
          rw [ht] at l a ⊢
          convert add_le_add l (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) using 1
          ring
        _ = (((heavy r).filter (fun d => height d = h)).card:ℝ) *
            (4/(h:ℝ)+16/(h:ℝ)^2) := by simp; ring
        _ ≤ (4*(h:ℝ)) * (4/(h:ℝ)+16/(h:ℝ)^2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast count_shell_sharp r h (Finset.mem_Icc.mp hh).1
        _ ≤ 80 := by
          field_simp
          nlinarith [sq_nonneg ((h:ℝ)-1)]
    _ = 80*r := by simp [Nat.card_Icc,mul_comm]

end
end NoFourCircle.FirstDirections

namespace NoFourCircle.ThirdGraph
open FirstDirections SecondGraph

theorem rank_sharp (r : ℕ) (hr : 1 ≤ r) : (slots r).length ≤ 12*r^2 := by
  rw [(rank r hr).1]
  change 3 * (FirstDirections.heavy r).toList.length ≤ _
  rw [Finset.length_toList]
  have h := heavy_card_sharp r
  have q := Nat.mul_le_mul_left r hr
  nlinarith

end NoFourCircle.ThirdGraph
