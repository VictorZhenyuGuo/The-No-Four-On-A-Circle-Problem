import NoFourOnACircleV3_2_LineRecord
import NoFourOnACircleV3_1_AxisVacancy

namespace NoFourCircle.ThirdLayer.TwoLineRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- At fixed x,u,v there is at most one other root with the same queried
bisector. The assertion is valid even without a line parametrization. -/
theorem one_partner (L : Finset Site) (x u v : Site) :
    (L.filter (fun y=>ProbeGraph.axisOf x u=ProbeGraph.axisOf y v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply ProbeGraph.opposite_unique (p:=v)
  rw [ProbeGraph.axis_symmetric v a,ProbeGraph.axis_symmetric v b]
  exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2

def bad (M : Finset Site) (x y : Site) := x=y ∨ x∈M ∨ y∈M ∨
  ∃ u∈M, ∃ v∈M, ProbeGraph.axisOf x u=ProbeGraph.axisOf y v

private theorem per_root (L M : Finset Site) (x : Site) (hx : x∉M) :
    (L.filter (bad M x)).card≤1+M.card+M.card^2 := by
  let E := (M.product M).biUnion (fun uv=>L.filter (fun y=>ProbeGraph.axisOf x uv.1=ProbeGraph.axisOf y uv.2))
  have cover : L.filter (bad M x) ⊆ ({x} ∪ M) ∪ E := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with eq|false|mark|query
    · simp [eq]
    · exact (hx false).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ mark)
    · obtain ⟨u,hu,v,hv,z⟩ := query
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,z⟩⟩)
  have ce : E.card ≤ M.card^2 := by
    apply Finset.card_biUnion_le.trans
    apply le_trans (Finset.sum_le_sum (fun uv (_ : uv ∈ M.product M)=>one_partner L x uv.1 uv.2))
    simp [pow_two]
  have cm := Finset.card_union_le ({x} : Finset Site) M
  rw [Finset.card_singleton] at cm
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add cm ce))

theorem omitted_pairs (L M : Finset Site) :
    ∑x∈L,(L.filter (bad M x)).card ≤ L.card*(1+2*M.card+M.card^2) := by
  calc
    _ ≤ ∑x∈L, ((if x∈M then L.card else 0)+(1+M.card+M.card^2)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases mem : x∈M
      · rw [if_pos mem]; exact (Finset.card_filter_le ..).trans (by omega)
      · simpa [mem] using per_root L M x mem
    _ = (L∩M).card*L.card + L.card*(1+M.card+M.card^2) := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      have a := Nat.mul_le_mul_right L.card (Finset.card_le_card (Finset.inter_subset_right : L∩M⊆M))
      nlinarith

/-- Common-line diagonal losses on the record's own probability
scale. The root weights can depend on the same entire history. -/
theorem actual_omission {Ω : Type*} (O : Finset Ω) (mass : Ω→ℚ) (nonneg : ∀o∈O,0≤mass o)
    (S T : Ω→List Site) (m : Model) (d : Direction) (p : Site) (F : LineRecords.Record Site)
    (L M : Finset Site) (n : ℕ) (np : 0<n) (length : L.card≤n) (marks : M.card≤2)
    (W P : ℚ) (weight : ∀o∈O,∀q∈L,|m.actual (S o) (T o) q|≤W)
    (record : ∑o∈O,(if actualRecord d p (S o) (T o)=F then mass o else 0) ≤ P)
    (P0 : 0≤P) :
    |∑x∈L, ∑y∈L.filter (bad M x), ∑o∈O, if actualRecord d p (S o) (T o)=F
      then mass o*m.actual (S o) (T o) x*m.actual (S o) (T o) y else 0|/(n:ℚ)^2 ≤ 9*W^2*P/n := by
  have one x (hx : x∈L) y (hy : y∈L) :
      |∑o∈O, if actualRecord d p (S o) (T o)=F then mass o*m.actual (S o) (T o) x*m.actual (S o) (T o) y else 0|≤P*W^2 := by
    calc
      _ ≤ ∑o∈O, |if actualRecord d p (S o) (T o)=F then mass o*m.actual (S o) (T o) x*m.actual (S o) (T o) y else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑o∈O, (if actualRecord d p (S o) (T o)=F then mass o else 0)*W^2 := by
        apply Finset.sum_le_sum; intro o ho
        split_ifs
        · rw [abs_mul,abs_mul,abs_of_nonneg (nonneg o ho),mul_assoc,pow_two]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (weight o ho x hx) (weight o ho y hy)
            (abs_nonneg _) ((abs_nonneg _).trans (weight o ho x hx))) (nonneg o ho)
        · simp
      _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right record (sq_nonneg _)
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have ct : (∑x∈L,(L.filter (bad M x)).card)≤9*n := by
    apply (omitted_pairs L M).trans
    have two : M.card^2≤4 := by nlinarith
    calc _ ≤ n*9 := Nat.mul_le_mul length (by omega)
         _ = _ := Nat.mul_comm _ _
  have e := Finset.abs_sum_le_sum_abs (fun x=>∑y∈L.filter (bad M x), ∑o∈O, if actualRecord d p (S o) (T o)=F then mass o*m.actual (S o) (T o) x*m.actual (S o) (T o) y else 0) L
  have X := e.trans (Finset.sum_le_sum (fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun y hy=>one x hx y (Finset.mem_filter.mp hy).1))))
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Nat.cast_sum] at X
  have C : ((∑x∈L,(L.filter (bad M x)).card : ℕ):ℚ) ≤ 9*n := by exact_mod_cast ct
  have z := X.trans (mul_le_mul_of_nonneg_right C (mul_nonneg P0 (sq_nonneg W)))
  rw [div_le_div_iff₀ (sq_pos_of_pos nr) nr]
  nlinarith [mul_le_mul_of_nonneg_right z nr.le]

end
end NoFourCircle.ThirdLayer.TwoLineRoots
