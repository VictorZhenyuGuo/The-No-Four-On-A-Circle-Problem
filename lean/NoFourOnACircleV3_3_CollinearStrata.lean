import NoFourOnACircleV3_3_CollinearPairs

/-! Explicit cardinality bounds for every stratum entering the second moment
of the actual light-collinear-four-set count. -/
namespace NoFourCircle.CollinearPairs
open DeletionConcentration
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev allPairs (n r : ℕ) := (family n r) ×ˢ (family n r)
abbrev stratum (n r k : ℕ) (regular : Bool) := pairStratum (allPairs n r) k regular

theorem stratum_subset (n r k : ℕ) (regular : Bool) : stratum n r k regular ⊆ allPairs n r :=
  Finset.filter_subset ..

theorem stratum_size {n r k : ℕ} {regular : Bool} {p : Finset GridPoint × Finset GridPoint}
    (hp : p ∈ stratum n r k regular) : (p.1 ∪ p.2).card = k :=
  congrArg Prod.fst (Finset.mem_filter.mp hp).2

theorem stratum_bad {n r k : ℕ} {p : Finset GridPoint × Finset GridPoint}
    (hp : p ∈ stratum n r k false) : ¬noSpecial (p.1 ∪ p.2) := by
  have eq := congrArg Prod.snd (Finset.mem_filter.mp hp).2
  change decide (noSpecial (p.1 ∪ p.2)) = false at eq
  exact of_decide_eq_false eq

theorem stratum_inter {n r k : ℕ} {regular : Bool} {p : Finset GridPoint × Finset GridPoint}
    (hp : p ∈ stratum n r k regular) : k + (p.1 ∩ p.2).card = 8 := by
  have mem := Finset.mem_product.mp (stratum_subset n r k regular hp)
  have h := Finset.card_union_add_card_inter p.1 p.2
  rw [family_four mem.1, family_four mem.2, stratum_size hp] at h
  exact h

theorem stratum_hit {n r k : ℕ} {regular : Bool} (hk : k < 8)
    {p : Finset GridPoint × Finset GridPoint} (hp : p ∈ stratum n r k regular) :
    ¬Disjoint p.1 p.2 := by
  have h := stratum_inter hp
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (p.1 ∩ p.2).card)
  exact Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

theorem stratum_outside_range {n r k : ℕ} (hk : k < 4 ∨ 8 < k) (regular : Bool) :
    stratum n r k regular = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have mem := Finset.mem_product.mp (stratum_subset n r k regular hp)
  have lo := Finset.card_le_card (Finset.subset_union_left : p.1 ⊆ p.1 ∪ p.2)
  have hi := Finset.card_union_le p.1 p.2
  rw [family_four mem.1, stratum_size hp] at lo
  rw [family_four mem.1, family_four mem.2, stratum_size hp] at hi
  omega

theorem stratum4_bound (n r : ℕ) (regular : Bool) :
    (stratum n r 4 regular).card ≤ (family n r).card := by
  have sub : stratum n r 4 regular ⊆ (family n r).image (fun V => (V,V)) := by
    intro p hp
    have mem := Finset.mem_product.mp (stratum_subset n r 4 regular hp)
    have eq1 : p.1 = p.1 ∪ p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [stratum_size hp, family_four mem.1])
    have eq2 : p.2 = p.1 ∪ p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [stratum_size hp, family_four mem.2])
    exact Finset.mem_image.mpr ⟨p.1, mem.1, Prod.ext rfl (eq1.trans eq2.symm)⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le)

theorem stratum_small_exceptional {n r k : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) (hk : k ≤ 6) :
    stratum n r k false = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have mem := Finset.mem_product.mp (stratum_subset n r k false hp)
  have hi := stratum_inter hp
  exact stratum_bad hp (multioverlap_noSpecial hr rn mem.1 mem.2 (by omega))

theorem stratum5_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) (regular : Bool) :
    r^2*(stratum n r 5 regular).card ≤ 20000*n^6 := by
  simpa using multioverlap_bound hr rn 1 (by omega) (stratum n r 5 regular)
    (stratum_subset ..) (fun _ hp => stratum_size hp)

theorem stratum6_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) (regular : Bool) :
    r^3*(stratum n r 6 regular).card ≤ 82944*n^7 := by
  simpa using multioverlap_bound hr rn 2 (by omega) (stratum n r 6 regular)
    (stratum_subset ..) (fun _ hp => stratum_size hp)

theorem stratum7_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) (regular : Bool) :
    r^2*(stratum n r 7 regular).card ≤ 256*n^8 :=
  intersecting_bound hr rn _ (stratum_subset ..) (fun _ hp => stratum_hit (by omega) hp)

theorem stratum7_exceptional {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    (stratum n r 7 false).card ≤ 262144*(family n r).card*n^2*(n.log2+1) :=
  overlap_special_bound hr rn _ (stratum_subset ..)
    (fun _ hp => stratum_hit (by omega) hp) (fun _ hp => stratum_bad hp)

theorem stratum8_bound (n r : ℕ) (regular : Bool) :
    (stratum n r 8 regular).card ≤ (family n r).card^2 := by
  simpa only [Finset.card_product, pow_two] using Finset.card_le_card (stratum_subset n r 8 regular)

theorem stratum8_exceptional {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    r*(stratum n r 8 false).card ≤ 256*(family n r).card*n^4 :=
  special_cross_bound hr rn _ (stratum_subset ..) (fun _ hp => stratum_bad hp)

end
end NoFourCircle.CollinearPairs
