import NoFourOnACircleV3_3_HostPairReference

/-! # Geometric omission costs on any subset of the actual reflected support -/
namespace NoFourCircle.ThirdLayer.HostPairLoss
open AxisVacancy TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem diagonal_loss_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site) (m : Model)
    (a : Axis) (n : ℕ) (np : 0<n) (A : Finset Chord) (included : A⊆reflectedPairs (grid n) m.heavy a) (W K : ℚ) (ww : 0≤W) (k0 : 0≤K)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀e∈A, |m.actual (S o) (T o) e.1|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n) :
    (∑e∈A, |meanPair O μ S T m a e e|)/(n:ℚ)^2 ≤ W^2*K/n := by
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by
    exact_mod_cast (Finset.card_le_card included).trans ((pair_count (grid n) m.heavy a).trans (grid_card n))
  have pt (e) (he : e∈A) : |meanPair O μ S T m a e e|≤W^2*(K/n) := by
    have ax := ((mem_pairs _ _ _ _).1 (included he)).2.2.2.2
    exact per_pair O μ S T m a e e W (K/n) ww μ0 ax ax (fun o ho=>⟨cap o ho e he,cap o ho e he⟩) (by simpa using one e.2)
  have agg := Finset.sum_le_sum pt
  rw [Finset.sum_const,nsmul_eq_mul] at agg
  have ns := mul_le_mul_of_nonneg_right sz (mul_nonneg (sq_nonneg W) (div_nonneg k0 nr.le))
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  exact (agg.trans ns).trans_eq (by ring)


theorem distinct_exception_loss_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ)
    (np : 0<n) (A : Finset Chord) (included : A⊆reflectedPairs (grid n) m.heavy a) (W K : ℚ) (ww : 0≤W) (μ0 : ∀o∈O,0≤μ o)
    (cap : ∀o∈O,∀e∈A, |m.actual (S o) (T o) e.1|≤W)
    (two : ∀p q, p≠q →
        (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    (∑e∈A, ∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 4*(1+(dirs.card:ℚ)*n)*W^2*K^2/(n:ℚ)^2 := by
  let C (e : Chord) := A.filter (fun f=>f≠e ∧ Exceptional dirs e f)
  let L := W^2*(K/(n:ℚ))^2
  let cnt := 4*(1+(dirs.card:ℚ)*n)
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have L0 : 0≤L := by dsimp [L]; positivity
  have cardF (e : Chord) : ((C e).card:ℚ)≤cnt := by
    have sub : C e ⊆ (reflectedPairs (grid n) m.heavy a).filter (fun f=>Exceptional dirs e f) := fun f hf=>
      Finset.mem_filter.mpr ⟨included (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2.2⟩
    dsimp [cnt]
    exact_mod_cast (Finset.card_le_card sub).trans (exceptional_per_root n dirs nz m.heavy a e)
  have pt (e) (he : e∈A) (f) (hf : f∈C e) : |meanPair O μ S T m a e f|≤L := by
    have fA := (Finset.mem_filter.mp hf).1
    have ne : e.2≠f.2 := fun h=> (Finset.mem_filter.mp hf).2.1
      ((endpoint_injective true (included he) (included fA) h).symm)
    exact per_pair O μ S T m a e f W _ ww μ0 ((mem_pairs _ _ _ _).1 (included he)).2.2.2.2
      ((mem_pairs _ _ _ _).1 (included fA)).2.2.2.2 (fun o ho=>⟨cap o ho e he,cap o ho f fA⟩) (two _ _ ne)
  have inner (e) (he : e∈A) : (∑f∈C e, |meanPair O μ S T m a e f|)≤cnt*L := by
    have q := Finset.sum_le_sum (pt e he)
    rw [Finset.sum_const,nsmul_eq_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_right (cardF e) L0)
  have u := Finset.sum_le_sum inner
  rw [Finset.sum_const,nsmul_eq_mul] at u
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (Finset.card_le_card included).trans ((pair_count (grid n) m.heavy a).trans (grid_card n))
  have nn : 0≤cnt*L := by dsimp [cnt]; positivity
  have final := u.trans (mul_le_mul_of_nonneg_right sz nn)
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  apply final.trans_eq
  dsimp [L,cnt]
  field_simp

theorem both_losses_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ) (np : 0<n)
    (A : Finset Chord) (included : A⊆reflectedPairs (grid n) m.heavy a) (W K U : ℚ) (w0 : 0≤W) (k0 : 0≤K) (wu : W≤U) (ku : K≤U) (du : 1+(dirs.card:ℚ)≤U)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀e∈A, |m.actual (S o) (T o) e.1|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n)
    (two : ∀p q, p≠q → (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    ((∑e∈A, |meanPair O μ S T m a e e|) +
      ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 5*U^5/n := by
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have d0 : (0:ℚ)≤dirs.card := by positivity
  have u1 : 1≤U := by linarith only [du,d0]
  have u0 : 0≤U := le_trans (by norm_num) u1
  have wd := pow_le_pow_left₀ w0 wu 2
  have wdk := mul_le_mul wd ku k0 (sq_nonneg U)
  have kU := pow_le_pow_left₀ k0 ku 2
  have wdk2 := mul_le_mul wd kU (sq_nonneg K) (sq_nonneg U)
  have rep := diagonal_loss_on O μ S T m a n np A included W K w0 k0 μ0 cap one
  have exc := distinct_exception_loss_on O μ S T m dirs nz a n np A included W K w0 μ0 cap two
  have hfrac : 1+(dirs.card:ℚ)*n≤U*n := by
    linarith only [mul_le_mul_of_nonneg_right du nr.le,n1]
  have diag : W^2*K/n≤U^5/n := by
    apply div_le_div_of_nonneg_right _ nr.le
    apply wdk.trans
    rw [←pow_succ]
    exact pow_le_pow_right₀ u1 (by decide)
  have cross : 4*(1+(dirs.card:ℚ)*n)*W^2*K^2/(n:ℚ)^2 ≤ 4*U^5/n := by
    apply (div_le_div_iff₀ (sq_pos_of_pos nr) nr).2
    have a1 := mul_le_mul hfrac wdk2 (mul_nonneg (sq_nonneg W) (sq_nonneg K))
      (mul_nonneg u0 nr.le)
    nlinarith only [mul_le_mul_of_nonneg_right a1 nr.le]
  have res := (add_le_add (rep.trans diag) (exc.trans cross))
  rw [add_div]
  exact res.trans_eq (by ring)


end
end NoFourCircle.ThirdLayer.HostPairLoss
