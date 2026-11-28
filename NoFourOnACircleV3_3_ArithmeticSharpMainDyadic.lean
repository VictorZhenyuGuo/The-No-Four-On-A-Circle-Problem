import NoFourOnACircleV3_3_ArithmeticSharpMainCount

/-! # Summing the main branch over bounded normalized areas -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

theorem sharp_main_parameter_count_bounded_area (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ H R : ℕ,1≤H→∀ S : Finset MainPoint,
      (∀ q∈S,MainModel q)→
      (∀ q∈S,area q.1 4≤H)→
      (∀ q∈S,area q.1 2≠area q.1 1 ∧ area q.1 2≠area q.1 3)→
      (∀ q∈S,gaussianNorm (mainMiddle q)≤R)→
      (∀ q∈S,mainWeight q.1≤R)→
      (S.card:ℝ)≤C*(H.log2+1:ℝ)*R*(H:ℝ)^(2/5+ε) := by
  classical
  obtain ⟨C,cp,cb⟩ := sharp_main_parameter_count ε ep
  refine ⟨C,cp,?_⟩
  intro H R _ S model bounded nonsym norm branch
  let shell := fun q : MainPoint => (area q.1 4).log2
  let J := S.image shell
  let F (j : ℕ) := S.filter (fun q => shell q=j)
  have js : J⊆Finset.range (H.log2+1) := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have bound : (area q.1 4).log2≤H.log2 := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.log_mono_right (bounded q hq)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le bound)
  have each (j : ℕ) (hj : j∈J) : ((F j).card:ℝ)≤C*R*(H:ℝ)^(2/5+ε) := by
    have range (q : MainPoint) (hq : q∈F j) : 2^j≤area q.1 4 ∧ area q.1 4≤2*(2^j) := by
      obtain ⟨hq,index⟩ := Finset.mem_filter.mp hq
      have pos:=SideParameters.area_pos q.1 (model q hq).good.1 4
      have index : (area q.1 4).log2=j := index
      refine ⟨?_,?_⟩
      · simpa only [index] using Nat.log2_self_le pos.ne'
      · have h := (Nat.log2_lt pos.ne').mp (show (area q.1 4).log2<j+1 by omega)
        simpa only [pow_succ,mul_comm] using h.le
    have b:=cb (2^j) R (by positivity) (F j)
      (fun q hq => model q (Finset.mem_filter.mp hq).1) range
      (fun q hq => nonsym q (Finset.mem_filter.mp hq).1)
      (fun q hq => norm q (Finset.mem_filter.mp hq).1)
      (fun q hq => branch q (Finset.mem_filter.mp hq).1)
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hj
    have hqf : q∈F j := Finset.mem_filter.mpr ⟨hq,eq⟩
    have low := (range q hqf).1.trans (bounded q hq)
    have lower : ((2^j:ℕ):ℝ)≤H := by exact_mod_cast low
    exact b.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) lower (by linarith)) (by positivity))
  have cardJ : J.card≤H.log2+1 := by simpa using Finset.card_le_card js
  have cards : (S.card:ℝ)=∑ j∈J,((F j).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image shell S
  calc
    (S.card:ℝ)=∑ j∈J,((F j).card:ℝ) := cards
    _ ≤ ∑ _j∈J,(C*R*(H:ℝ)^(2/5+ε)) := Finset.sum_le_sum each
    _ = (J.card:ℝ)*(C*R*(H:ℝ)^(2/5+ε)) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (H.log2+1:ℝ)*(C*R*(H:ℝ)^(2/5+ε)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cardJ) (by positivity)
    _ = _ := by ring

end
end NoFourCircle.Arithmetic
