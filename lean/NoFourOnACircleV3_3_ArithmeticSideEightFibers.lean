import NoFourOnACircleV3_3_ArithmeticSideInterval

/-! # Fixed seven-factor fibres for the simplified HK Lemma 8 -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

/-- Fixed factors in HK8: e1,e3,e134,e01,e03,e12,e23. -/
def hk8Key (v : SideParameters) : Fin 7 → ℕ := ![v 1,v 3,v 10,v 5,v 6,v 7,v 8]

theorem hk8Key_eq_iff (v : SideParameters) (c : Fin 7 → ℕ) : hk8Key v=c ↔
    v 1=c 0 ∧ v 3=c 1 ∧ v 10=c 2 ∧ v 5=c 3 ∧ v 6=c 4 ∧ v 7=c 5 ∧ v 8=c 6 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4,congrFun h 5,congrFun h 6⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    funext i
    fin_cases i <;> assumption

/-- The determined product e4*e024. -/
def hk8Dividend (c : Fin 7 → ℕ) : ℕ := c 0*c 3*c 5+c 1*c 4*c 6

private theorem key_relation (v : SideParameters) (c : Fin 7 → ℕ)
    (fixed : hk8Key v=c) (rel : Relations v) : v 4*v 9=hk8Dividend c := by
  obtain ⟨h1,h3,h10,h5,h6,h7,h8⟩ := (hk8Key_eq_iff v c).mp fixed
  have h := rel.2
  rw [h1,h3,h5,h6,h7,h8] at h
  exact h.symm

private theorem key_ext {v w : SideParameters} {c : Fin 7 → ℕ}
    (vg : Good v) (wg : Good w) (vc : hk8Key v=c) (wc : hk8Key w=c)
    (h0 : v 0=w 0) (h2 : v 2=w 2) (h9 : v 9=w 9) : v=w := by
  obtain ⟨v1,v3,v10,v5,v6,v7,v8⟩ := (hk8Key_eq_iff v c).mp vc
  obtain ⟨w1,w3,w10,w5,w6,w7,w8⟩ := (hk8Key_eq_iff w c).mp wc
  apply ext_of_core_sides wg.1 vg.2.2 wg.2.2
  · funext i
    fin_cases i
    · exact h0
    · exact v1.trans w1.symm
    · exact h2
    · exact v3.trans w3.symm
    · exact h9
    · exact v10.trans w10.symm
  · funext i
    fin_cases i
    · exact v5.trans w5.symm
    · exact v6.trans w6.symm
    · exact v7.trans w7.symm
    · exact v8.trans w8.symm

private theorem linear_fiber_weight_bound (n A B k E x y z D : ℝ)
    (ap : 0 < A) (bp : 0 < B) (kp : 0 < k) (ep : 1 ≤ E)
    (xp : 0 < x) (yp : 0 < y) (zp : 0 < z)
    (count : n*A*B*k ≤ 2*D+A*B*k) (low : D ≤ E*k*z) :
    n/(x*y*E*z^2) ≤ 2/(x*y*z*A*B)+1/(x*y*z^2) := by
  have epos : 0 < E := lt_of_lt_of_le zero_lt_one ep
  have c : n ≤ 2*D/(A*B*k)+1 := by
    calc
      n ≤ (2*D+A*B*k)/(A*B*k) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [count])
      _ = _ := by field_simp
  have main : (2*D/(A*B*k))/(x*y*E*z^2) ≤ 2/(x*y*z*A*B) := by
    have ratio : D/(E*k*z) ≤ 1 := (div_le_one (by positivity)).mpr low
    calc
      _ = (2/(x*y*z*A*B))*(D/(E*k*z)) := by field_simp
      _ ≤ (2/(x*y*z*A*B))*1 := mul_le_mul_of_nonneg_left ratio (by positivity)
      _ = _ := mul_one _
  have rem : 1/(x*y*E*z^2) ≤ 1/(x*y*z^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ep (show 0 ≤ x*y*z^2 by positivity)]
  calc
    _ ≤ (2*D/(A*B*k)+1)/(x*y*E*z^2) := (div_le_div_iff_of_pos_right (by positivity)).mpr c
    _ = (2*D/(A*B*k))/(x*y*E*z^2)+1/(x*y*E*z^2) := add_div _ _ _
    _ ≤ _ := add_le_add main rem

/-- With the seven core coordinates and e024 fixed, the remaining
positive linear equation gives the two-term weighted bound. -/
theorem hk8_fixed_divisor_weight (T : Finset SideParameters) (c : Fin 7 → ℕ) (k D : ℕ)
    (good : ∀ v ∈ T, Good v) (fixed : ∀ v ∈ T, hk8Key v=c) (level : ∀ v ∈ T,v 9=k)
    (range : ∀ v ∈ T,D≤area v 4 ∧ area v 4≤2*D) :
    (∑ v∈T,weight v) ≤ 2/((c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6)+1/((c 0:ℝ)*c 1*(c 2:ℝ)^2) := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have wg := good w hw
    obtain ⟨w1,w3,w10,w5,w6,w7,w8⟩ := (hk8Key_eq_iff w c).mp (fixed w hw)
    have kp : 0 < k := level w hw ▸ wg.1 9
    have ep : 0 < w 4 := wg.1 4
    have cp (i : Fin 7) : 0 < c i := by
      rw [←fixed w hw]
      fin_cases i
      · exact wg.1 1
      · exact wg.1 3
      · exact wg.1 10
      · exact wg.1 5
      · exact wg.1 6
      · exact wg.1 7
      · exact wg.1 8
    have cr (i : Fin 7) : (0:ℝ) < c i := by exact_mod_cast cp i
    have cr0 := cr 0; have cr1 := cr 1; have cr2 := cr 2; have cr3 := cr 3
    have cr4 := cr 4; have cr5 := cr 5; have cr6 := cr 6
    have e4 (v) (hv : v ∈ T) : v 4=w 4 := by
      apply Nat.mul_right_cancel kp
      have a := key_relation v c (fixed v hv) (good v hv).2.2
      have b := key_relation w c (fixed w hw) wg.2.2
      rw [level v hv] at a
      rw [level w hw] at b
      exact a.trans b.symm
    let proj := fun v : SideParameters => (v 0,v 2)
    have inj : Set.InjOn proj (T : Set SideParameters) := by
      intro v hv u hu eq
      exact key_ext (good v hv) (good u hu) (fixed v hv) (fixed u hu)
        (congrArg Prod.fst eq) (congrArg Prod.snd eq) ((level v hv).trans (level u hu).symm)
    have cop : (c 3*c 4).Coprime (c 5*c 6) := by
      rw [←w5,←w6,←w7,←w8]
      apply Nat.Coprime.mul_left
      all_goals apply Nat.Coprime.mul_right
      all_goals exact wg.2.1 _ _ (by decide) (by decide)
    have count := positive_linear_pair_count (T.image proj) (c 3*c 4) (c 5*c 6) (w 4*c 2)
      (2*D/((c 3*c 4)*k)) (Nat.mul_pos (cp 5) (cp 6)) cop
      (by
        intro p hp
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v1,v3,v10,v5,v6,v7,v8⟩ := (hk8Key_eq_iff v c).mp (fixed v hv)
        have h := (good v hv).2.2.1
        rw [v5,v6,v7,v8,v10,e4 v hv] at h
        dsimp only [proj]
        nlinarith only [h])
      (by
        intro p hp
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v1,v3,v10,v5,v6,v7,v8⟩ := (hk8Key_eq_iff v c).mp (fixed v hv)
        have h := (area_le_total v (good v hv).2.2 0).trans (range v hv).2
        change v 0*v 5*v 6*v 9≤2*D at h
        rw [v5,v6,level v hv] at h
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (cp 3) (cp 4)) kp)).mpr
        dsimp only [proj]
        nlinarith only [h])
    rw [Finset.card_image_iff.mpr inj] at count
    have countK : T.card*(c 3*c 4)*(c 5*c 6)*k ≤ 2*D+(c 3*c 4)*(c 5*c 6)*k := by
      have mult := Nat.mul_le_mul_right ((c 3*c 4)*k) count
      have dv := Nat.div_mul_le_self (2*D) ((c 3*c 4)*k)
      nlinarith only [mult,dv]
    have low : D≤w 4*k*c 2 := by
      have h := (range w hw).1
      change D≤w 4*w 9*w 10 at h
      simpa only [level w hw,w10] using h
    have bound := linear_fiber_weight_bound T.card ((c 3:ℝ)*c 4) ((c 5:ℝ)*c 6) k (w 4) (c 0) (c 1) (c 2) D
      (by positivity) (by positivity) (by exact_mod_cast kp) (by exact_mod_cast ep)
      cr0 cr1 cr2 (by exact_mod_cast countK) (by exact_mod_cast low)
    have sum : (∑ v∈T,weight v) = (T.card:ℝ)/((c 0:ℝ)*c 1*w 4*(c 2:ℝ)^2) := by
      calc
        _ = ∑ _v∈T,1/((c 0:ℝ)*c 1*w 4*(c 2:ℝ)^2) := Finset.sum_congr rfl (by
          intro v hv
          obtain ⟨v1,v3,v10,_⟩ := (hk8Key_eq_iff v c).mp (fixed v hv)
          unfold weight
          rw [v1,v3,v10,e4 v hv])
        _ = _ := by simp [div_eq_mul_inv]
    rw [sum]
    convert bound using 1; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
    positivity

theorem hk8Key_bounds (v : SideParameters) (good : Good v) (i : Fin 7) :
    0 < hk8Key v i ∧ hk8Key v i ≤ area v 4 := by
  have b (j : Fin 11) : 0 < v j ∧ v j ≤ area v 4 := ⟨good.1 j,coordinate_le_total v good j⟩
  fin_cases i
  · exact b 1
  · exact b 3
  · exact b 10
  · exact b 5
  · exact b 6
  · exact b 7
  · exact b 8

theorem hk8Dividend_bounds (v : SideParameters) (good : Good v) :
    0 < hk8Dividend (hk8Key v) ∧ hk8Dividend (hk8Key v) ≤ area v 4 := by
  have eq := key_relation v (hk8Key v) rfl good.2.2
  rw [←eq]
  exact ⟨Nat.mul_pos (good.1 4) (good.1 9),Nat.le_mul_of_pos_right _ (good.1 10)⟩

/-- Summing over the divisors of the determined product e4*e024 gives the
full fixed-key weighted estimate, without a symmetry restriction. -/
theorem hk8_fixed_key_weight (T : Finset SideParameters) (c : Fin 7 → ℕ) (D : ℕ)
    (good : ∀ v ∈ T, Good v) (fixed : ∀ v ∈ T,hk8Key v=c)
    (range : ∀ v ∈ T,D≤area v 4 ∧ area v 4≤2*D) :
    (∑ v∈T,weight v) ≤ ((hk8Dividend c).divisors.card:ℝ)*
      (2/((c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6)+1/((c 0:ℝ)*c 1*(c 2:ℝ)^2)) := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨v,hv⟩ := ne
    have np : 0 < hk8Dividend c := by simpa only [fixed v hv] using (hk8Dividend_bounds v (good v hv)).1
    let J := T.image (fun v => v 9)
    have sub : J ⊆ (hk8Dividend c).divisors := by
      intro k hk
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hk
      have eq := key_relation w c (fixed w hw) (good w hw).2.2
      refine Nat.mem_divisors.mpr ⟨?_,np.ne'⟩
      rw [←eq]
      exact dvd_mul_left _ _
    have each (k) (_hk : k ∈ J) : (∑ v∈T.filter (fun v => v 9=k),weight v) ≤
        2/((c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6)+1/((c 0:ℝ)*c 1*(c 2:ℝ)^2) :=
      hk8_fixed_divisor_weight _ c k D
        (fun v hv => good v (Finset.mem_filter.mp hv).1)
        (fun v hv => fixed v (Finset.mem_filter.mp hv).1)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun v hv => range v (Finset.mem_filter.mp hv).1)
    have regroup : (∑ k∈J,∑ v∈T.filter (fun v => v 9=k),weight v) = ∑ v∈T,weight v :=
      Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem (fun w => w 9) hv) weight
    calc
      _ = _ := regroup.symm
      _ ≤ ∑ _k∈J,(2/((c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6)+1/((c 0:ℝ)*c 1*(c 2:ℝ)^2)) :=
        Finset.sum_le_sum each
      _ = (J.card:ℝ)*(2/((c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6)+1/((c 0:ℝ)*c 1*(c 2:ℝ)^2)) := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
    positivity

end
end NoFourCircle.Arithmetic
