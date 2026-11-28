import NoFourOnACircleV3_3_ArithmeticTauFactors
import NoFourOnACircleV3_3_ArithmeticRankin
import NoFourOnACircleV3_3_ArithmeticLogarithms
import NoFourOnACircleV3_3_ArithmeticSideSum

/-! # Summing the positive norm identity for small tau parameters -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- The norm identity leaves fewer than `n` positive triples with middle
coordinate `n`. This is the elementary sum in the last step of HK Lemma 9. -/
theorem additive_triple_weight_sum (T : Finset (Fin 3 → ℕ)) (E : ℕ) (A B : ℝ)
    (ap : 0≤A) (bp : 0≤B)
    (positive : ∀ v∈T,∀ i,0<v i)
    (additive : ∀ v∈T,v 0+v 2=v 1)
    (bounded : ∀ v∈T,v 1≤E) :
    (∑ v∈T,(A/(v 1:ℝ)^2+B))≤A*(∑ n∈Finset.Icc 1 E,1/(n:ℝ))+B*(E:ℝ)^2 := by
  classical
  let U := Finset.Icc 1 E
  let F (n : ℕ) := T.filter (fun v => v 1=n)
  have maps (v : Fin 3 → ℕ) (hv : v∈T) : v 1∈U :=
    Finset.mem_Icc.mpr ⟨positive v hv 1,bounded v hv⟩
  have counts (n : ℕ) : (F n).card≤n := by
    have injective : Set.InjOn (fun v : Fin 3 → ℕ => v 0) (F n) := by
      intro v hv w hw eq
      obtain ⟨hv,vn⟩ := Finset.mem_filter.mp hv
      obtain ⟨hw,wn⟩ := Finset.mem_filter.mp hw
      change v 0=w 0 at eq
      have ve:=additive v hv
      have we:=additive w hw
      funext i
      fin_cases i
      · exact eq
      · change v 1=w 1;omega
      · change v 2=w 2;omega
    have sub : (F n).image (fun v => v 0)⊆Finset.range n := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hv,vn⟩ := Finset.mem_filter.mp hv
      have add:=additive v hv
      have pos:=positive v hv 2
      exact Finset.mem_range.mpr (by omega)
    calc
      (F n).card=((F n).image (fun v => v 0)).card := (Finset.card_image_iff.mpr injective).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card sub
      _ = n := Finset.card_range n
  have each (n : ℕ) (hn : n∈U) :
      (∑ v∈F n,(A/(v 1:ℝ)^2+B))≤A/(n:ℝ)+B*n := by
    have np : (0:ℝ)<n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have equal : (∑ v∈F n,(A/(v 1:ℝ)^2+B))=((F n).card:ℝ)*(A/(n:ℝ)^2+B) := by
      calc
        _ = ∑ _v∈F n,(A/(n:ℝ)^2+B) := Finset.sum_congr rfl (fun v hv => by
          have vn : v 1=n := (Finset.mem_filter.mp hv).2
          rw [vn])
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
    rw [equal]
    have c : ((F n).card:ℝ)≤n := by exact_mod_cast counts n
    have h:=mul_le_mul_of_nonneg_right c (show 0≤A/(n:ℝ)^2+B by positivity)
    have eq : (n:ℝ)*(A/(n:ℝ)^2+B)=A/(n:ℝ)+B*n := by field_simp
    exact h.trans_eq eq
  have fibers := Finset.sum_fiberwise_of_maps_to (s:=T) (t:=U) (g:=fun v : Fin 3 → ℕ => v 1)
    maps (fun v => A/(v 1:ℝ)^2+B)
  have sum := Finset.sum_le_sum (fun n hn => each n hn)
  change (∑ n∈U,∑ v∈T.filter (fun v => v 1=n),(A/(v 1:ℝ)^2+B))≤_ at sum
  rw [fibers] at sum
  have big : (∑ n∈U,(n:ℝ))≤(E:ℝ)^2 := by
    have h:=Finset.sum_le_sum (fun n (hn : n∈U) =>
      (show (n:ℝ)≤E by exact_mod_cast (Finset.mem_Icc.mp hn).2))
    have card : U.card=E := by simp [U,Nat.card_Icc]
    simpa only [Finset.sum_const,card,nsmul_eq_mul,pow_two] using h
  calc
    (∑ v∈T,(A/(v 1:ℝ)^2+B))≤∑ n∈U,(A/(n:ℝ)+B*n) := sum
    _ = A*(∑ n∈U,1/(n:ℝ))+B*(∑ n∈U,(n:ℝ)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left big bp)

theorem harmonic_interval_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ E : ℕ,1≤E→
      (∑ n∈Finset.Icc 1 E,1/(n:ℝ))≤C*(E:ℝ)^ε := by
  classical
  obtain ⟨C,cp,cb⟩ := harmonic_box_subpower 1 (by norm_num) ε ep
  refine ⟨C,cp,?_⟩
  intro E hp
  let T := (Finset.Icc 1 E).image (fun n (_ : Fin 1) => n)
  have b := cb E hp T (by
    intro v hv i
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mp hn)
  dsimp only [T] at b
  rw [Finset.sum_image] at b
  · simpa only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one] using b
  · intro i _ j _ eq
    exact congrFun eq 0

end
end NoFourCircle.Arithmetic
