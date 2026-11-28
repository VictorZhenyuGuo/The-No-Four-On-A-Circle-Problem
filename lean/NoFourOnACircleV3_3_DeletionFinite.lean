import NoFourOnACircleV3_3_CollinearStrata
import NoFourOnACircleV3_2_CollinearClassification

/-! Finite hitting-set bounds and exact links to the core deletion statistic. -/
namespace NoFourCircle.ActualDeletion
open DeletionConcentration
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every finite hitting set pays at least one unit per obstruction, apart
from an explicit charge to ordered intersecting pairs. -/
theorem finite_hitting_lower (Q : Finset (Finset GridPoint)) (H : Finset GridPoint)
    (hit : ∀V∈Q, ∃x∈V, x∈H) : Q.card ≤ H.card + (overlaps Q).card := by
  let bad := Q.filter (fun V => ∃W∈Q, V≠W ∧ ¬Disjoint V W)
  let good := Q \ bad
  let partner (V : Finset GridPoint) :=
    if h : ∃W∈Q, V≠W ∧ ¬Disjoint V W then h.choose else V
  have partner_spec (V) (hv : V∈bad) : partner V ∈ Q ∧ V≠partner V ∧ ¬Disjoint V (partner V) := by
    have h := (Finset.mem_filter.mp hv).2
    dsimp only [partner]
    rw [dif_pos h]
    exact h.choose_spec
  have bad_bound : bad.card ≤ (overlaps Q).card := by
    apply Finset.card_le_card_of_injOn (fun V => (V, partner V))
    · intro V hv
      obtain ⟨mem, ne, meet⟩ := partner_spec V hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1, mem⟩, ne, meet⟩
    · intro V _ W _ eq
      exact congrArg Prod.fst eq
  let representative (V : Finset GridPoint) :=
    if h : ∃x∈V, x∈H then h.choose else (⟨0,0⟩ : GridPoint)
  have rep_spec (V) (hv : V∈Q) : representative V ∈ V ∧ representative V ∈ H := by
    have h := hit V hv
    dsimp only [representative]
    rw [dif_pos h]
    exact h.choose_spec
  have good_bound : good.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn representative
    · intro V hv
      exact (rep_spec V (Finset.mem_sdiff.mp hv).1).2
    · intro V hv W hw eq
      by_contra ne
      have vq := (Finset.mem_sdiff.mp hv).1
      have wq := (Finset.mem_sdiff.mp hw).1
      have meet : ¬Disjoint V W := Finset.not_disjoint_iff.mpr
        ⟨representative V, (rep_spec V vq).1, eq ▸ (rep_spec W wq).1⟩
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨vq, W, wq, ne, meet⟩)
  have bq : bad ⊆ Q := Finset.filter_subset ..
  have bc := Finset.card_le_card bq
  have gc : good.card = Q.card - bad.card := Finset.card_sdiff_of_subset bq
  omega

/-- One point from each nonempty obstruction is an explicit finite hitting list. -/
theorem finite_hitting_upper (Q : Finset (Finset GridPoint))
    (nonempty : ∀V∈Q, V.Nonempty) :
    ∃ hits : List GridPoint, hits.length = Q.card ∧ ∀V∈Q, ∃x∈V, x∈hits := by
  let representative (V : Finset GridPoint) :=
    if h : V.Nonempty then h.choose else (⟨0,0⟩ : GridPoint)
  have rep_spec (V) (hv : V∈Q) : representative V ∈ V := by
    have h := nonempty V hv
    dsimp only [representative]
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨Q.toList.map representative, by simp, ?_⟩
  intro V hv
  exact ⟨representative V, rep_spec V hv, List.mem_map.mpr ⟨V, Finset.mem_toList.mpr hv, rfl⟩⟩

/-- A line certificate uses the actual integer coordinates. -/
def OnIntegerLine (V : Finset GridPoint) : Prop :=
  ∃a b c : ℤ, (a≠0 ∨ b≠0) ∧ ∀p∈V, a*p.x+b*p.y=c

theorem block_line {B : List GridPoint} (hb : PackingLaw.CollinearBlock B) :
    B.toFinset.card = 4 ∧ OnIntegerLine B.toFinset := by
  obtain ⟨p,q,r,s,rfl⟩ : ∃p q r s, B=[p,q,r,s] := by
    cases B with
    | nil => exact False.elim hb
    | cons p B => cases B with
      | nil => exact False.elim hb
      | cons q B => cases B with
        | nil => exact False.elim hb
        | cons r B => cases B with
          | nil => exact False.elim hb
          | cons s B => cases B with
            | nil => exact ⟨p,q,r,s,rfl⟩
            | cons t B => exact False.elim hb
  obtain ⟨dist, v, vz, vn, hq, hr, hs⟩ := hb
  have nd : [p,q,r,s].Nodup := by
    obtain ⟨a,b,c,d,e,f⟩ := dist
    simp [a,b,c,d,e,f]
  refine ⟨(List.toFinset_card_of_nodup nd).trans rfl, v.x, v.y, v.x*p.x+v.y*p.y, vn, ?_⟩
  intro t ht
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
  simp only [liftDot, liftDifference, vz, zero_mul, add_zero] at hq hr hs
  rcases ht with rfl | rfl | rfl | rfl <;> linarith

theorem block_of_line {B : List GridPoint} (nd : B.Nodup) (four : B.toFinset.card = 4)
    (line : OnIntegerLine B.toFinset) : PackingLaw.CollinearBlock B := by
  have len : B.length = 4 := by rwa [List.toFinset_card_of_nodup nd] at four
  obtain ⟨p,q,r,s,rfl⟩ := List.length_eq_four.mp len
  obtain ⟨a,b,c,nz,on⟩ := line
  have hp := on p (by simp)
  have hq := on q (by simp)
  have hr := on r (by simp)
  have hs := on s (by simp)
  refine ⟨?_, ⟨a,b,0⟩, rfl, nz, ?_, ?_, ?_⟩
  · simpa [FourDistinct, and_assoc] using nd
  all_goals simp only [liftDot, liftDifference, zero_mul, add_zero]; linarith

/-- Any finite collinear four-set inside a duplicate-free list appears among
its actual collinear blocks, independently of the list order. -/
theorem block_representation (A : List GridPoint) (nd : A.Nodup) (V : Finset GridPoint)
    (sub : V ⊆ A.toFinset) (four : V.card=4) (line : OnIntegerLine V) :
    ∃B∈PackingLaw.blocks A, B.toFinset=V := by
  let B := A.filter (fun p => decide (p∈V))
  have eq : B.toFinset=V := by
    ext p
    simp only [B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨List.mem_toFinset.mp (sub hp), hp⟩⟩
  refine ⟨B, PackingLaw.mem_blocks.mpr ⟨List.filter_sublist, ?_⟩, eq⟩
  exact block_of_line (nd.filter _) (eq ▸ four) (eq ▸ line)

/-- The sandwich for any family proved to be exactly the actual collinear
four-subsets. The following geometric module discharges this correspondence
for each outcome of the constructed sampler. -/
theorem deletion_sandwich (A : List GridPoint) (nd : A.Nodup)
    (Q : Finset (Finset GridPoint))
    (sound : ∀V∈Q, V ⊆ A.toFinset ∧ V.card=4 ∧ OnIntegerLine V)
    (complete : ∀B∈PackingLaw.blocks A, B.toFinset∈Q) :
    Q.card ≤ PackingLaw.deletionNumber A + (overlaps Q).card ∧
    PackingLaw.deletionNumber A ≤ Q.card := by
  constructor
  · obtain ⟨hits, hh, len⟩ := PackingLaw.deletion_attained A
    have lower := finite_hitting_lower Q hits.toFinset (by
      intro V hv
      obtain ⟨sub, four, line⟩ := sound V hv
      obtain ⟨B, hb, eq⟩ := block_representation A nd V sub four line
      obtain ⟨x, xb, xh⟩ := hh B hb
      exact ⟨x, eq ▸ List.mem_toFinset.mpr xb, List.mem_toFinset.mpr xh⟩)
    have card := List.toFinset_card_le hits
    omega
  · obtain ⟨hits, len, hh⟩ := finite_hitting_upper Q (by
      intro V hv
      exact Finset.card_pos.mp (by rw [(sound V hv).2.1]; decide))
    have upper := PackingLaw.deletion_le_hits A hits (by
      intro B hb
      obtain ⟨x, xb, xh⟩ := hh B.toFinset (complete B hb)
      exact ⟨x, List.mem_toFinset.mp xb, xh⟩)
    omega

end
end NoFourCircle.ActualDeletion
