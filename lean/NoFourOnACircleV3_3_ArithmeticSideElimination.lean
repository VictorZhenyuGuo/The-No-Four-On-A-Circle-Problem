import NoFourOnACircleV3_3_ArithmeticSideCount
import NoFourOnACircleV3_3_ArithmeticSimultaneousGcd

/-! # The nonzero divisor parameter in HK Lemma 7 -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- Elimination introduces one nonzero divisor of the core determinant.
The two excluded equalities are exactly the two symmetric cases. -/
theorem side_divisor_elimination (A B C D x y z w : ℕ) (xp : 0 < x)
    (xw : x.Coprime w) (yz : y.Coprime z)
    (balance : (x:ℤ)*((A:ℤ)*y-(B:ℤ)*z)=(w:ℤ)*((C:ℤ)*y-(D:ℤ)*z))
    (nonsym1 : D*z*w ≠ B*x*z) (nonsym2 : D*z*w ≠ C*y*w) :
    ∃ a : ℤ, a ≠ 0 ∧ a ∣ (A:ℤ)*D-(B:ℤ)*C ∧ (A:ℤ)*D-(B:ℤ)*C ≠ 0 ∧
      (A:ℤ)*y-(B:ℤ)*z=a*w ∧ (C:ℤ)*y-(D:ℤ)*z=a*x := by
  have cp : IsCoprime (x:ℤ) (w:ℤ) := xw.isCoprime
  have dv : (x:ℤ) ∣ (C:ℤ)*y-(D:ℤ)*z := cp.dvd_of_dvd_mul_left ⟨(A:ℤ)*y-(B:ℤ)*z,balance.symm⟩
  obtain ⟨a,ha⟩ := dv
  have second : (C:ℤ)*y-(D:ℤ)*z=a*x := by linear_combination ha
  have first : (A:ℤ)*y-(B:ℤ)*z=a*w := by
    apply mul_left_cancel₀ (by exact_mod_cast xp.ne' : (x:ℤ)≠0)
    linear_combination balance+(w:ℤ)*second
  have an : a ≠ 0 := by
    intro eq
    have same : (D:ℤ)*z*w=(C:ℤ)*y*w := by rw [eq] at second; linear_combination -(w:ℤ)*second
    exact nonsym2 (by exact_mod_cast same)
  have idy : (a:ℤ)*((D:ℤ)*w-(B:ℤ)*x)=((A:ℤ)*D-(B:ℤ)*C)*y := by
    linear_combination -(D:ℤ)*first+(B:ℤ)*second
  have idz : (a:ℤ)*((C:ℤ)*w-(A:ℤ)*x)=((A:ℤ)*D-(B:ℤ)*C)*z := by
    linear_combination -(C:ℤ)*first+(A:ℤ)*second
  have hn : (A:ℤ)*D-(B:ℤ)*C ≠ 0 := by
    intro eq
    rw [eq,zero_mul] at idy
    have eq0 := (mul_eq_zero.mp idy).resolve_left an
    have same : (D:ℤ)*z*w=(B:ℤ)*x*z := by linear_combination (z:ℤ)*eq0
    exact nonsym1 (by exact_mod_cast same)
  have hdiv : a ∣ (A:ℤ)*D-(B:ℤ)*C := by
    obtain ⟨s,t,bez⟩ := (show IsCoprime (y:ℤ) (z:ℤ) from yz.isCoprime)
    refine ⟨s*((D:ℤ)*w-(B:ℤ)*x)+t*((C:ℤ)*w-(A:ℤ)*x),?_⟩
    linear_combination -s*idy-t*idz-((A:ℤ)*D-(B:ℤ)*C)*bez
  exact ⟨a,an,hdiv,hn,first,second⟩

/-- The actual HK decomposition supplies the divisor parameter without
any additional arithmetic hypothesis. -/
theorem quadrilateral_side_elimination (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (coprime : ∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b))
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1)
    (even : d 0 + d 2 = d 4) (odd : d 1 + d 3 = d 4)
    (nonsym1 : d 2 ≠ d 1) (nonsym2 : d 2 ≠ d 3) :
    ∃ a : ℤ, a ≠ 0 ∧
      a ∣ (e {0}:ℤ)*e {2}*(e {0,2,4})^2-(e {1}:ℤ)*e {3}*(e {1,3,4})^2 ∧
      (e {0}:ℤ)*e {2}*(e {0,2,4})^2-(e {1}:ℤ)*e {3}*(e {1,3,4})^2 ≠ 0 ∧
      (e {0}:ℤ)*e {0,3}*e {0,2,4}-(e {1}:ℤ)*e {1,2}*e {1,3,4}=a*e {2,3} ∧
      (e {3}:ℤ)*e {0,3}*e {1,3,4}-(e {2}:ℤ)*e {1,2}*e {0,2,4}=a*e {0,1} := by
  obtain ⟨r1,r2⟩ := quadrilateral_factor_relations d e ep reconstruct support even odd
  obtain ⟨h0,h1,h2,h3,h4⟩ := quadrilateral_factor_products d e reconstruct support
  have ns1 : (e {2}*e {0,2,4})*e {1,2}*e {2,3} ≠ (e {1}*e {1,3,4})*e {0,1}*e {1,2} := by
    intro eq
    apply nonsym1
    rw [h1,h2]
    nlinarith only [congrArg (fun k : ℕ => k*e Finset.univ) eq]
  have ns2 : (e {2}*e {0,2,4})*e {1,2}*e {2,3} ≠ (e {3}*e {1,3,4})*e {0,3}*e {2,3} := by
    intro eq
    apply nonsym2
    rw [h2,h3]
    nlinarith only [congrArg (fun k : ℕ => k*e Finset.univ) eq]
  have bal : (e {0,1}:ℤ)*(((e {0}*e {0,2,4}:ℕ):ℤ)*e {0,3}-((e {1}*e {1,3,4}:ℕ):ℤ)*e {1,2}) =
      (e {2,3}:ℤ)*(((e {3}*e {1,3,4}:ℕ):ℤ)*e {0,3}-((e {2}*e {0,2,4}:ℕ):ℤ)*e {1,2}) := by
    have s1 := congrArg (Nat.cast : ℕ → ℤ) r1
    have s2 := congrArg (Nat.cast : ℕ → ℤ) r2
    push_cast at s1 s2 ⊢
    linear_combination (e {0,2,4}:ℤ)*s1-(e {1,3,4}:ℤ)*s2
  obtain ⟨a,an,ad,hn,f,s⟩ := side_divisor_elimination
    (e {0}*e {0,2,4}) (e {1}*e {1,3,4}) (e {3}*e {1,3,4}) (e {2}*e {0,2,4})
    (e {0,1}) (e {0,3}) (e {1,2}) (e {2,3}) (ep {0,1})
    (coprime _ _ (by decide) (by decide)) (coprime _ _ (by decide) (by decide)) bal ns1 ns2
  have core : (((e {0}*e {0,2,4}:ℕ):ℤ)*((e {2}*e {0,2,4}:ℕ):ℤ)-
      ((e {1}*e {1,3,4}:ℕ):ℤ)*((e {3}*e {1,3,4}:ℕ):ℤ)) =
      (e {0}:ℤ)*e {2}*(e {0,2,4})^2-(e {1}:ℤ)*e {3}*(e {1,3,4})^2 := by push_cast; ring
  refine ⟨a,an,core ▸ ad,core ▸ hn,?_,?_⟩
  · push_cast at f; linear_combination f
  · push_cast at s; linear_combination s

/-- Two side equations make the first two side factors determine the rest. -/
theorem side_equations_projection_injective (A B C D : ℕ) (dp : 0 < D) (a : ℤ) (an : a ≠ 0)
    (S : Finset (Fin 4 → ℕ))
    (eqs : ∀ v ∈ S, (A:ℤ)*v 1-(B:ℤ)*v 2=a*v 3 ∧ (C:ℤ)*v 1-(D:ℤ)*v 2=a*v 0) :
    Set.InjOn (fun v : Fin 4 → ℕ => (v 0,v 1)) (S : Set (Fin 4 → ℕ)) := by
  intro v hv w hw same
  have h0 := congrArg Prod.fst same
  have h1 := congrArg Prod.snd same
  dsimp only at h0 h1
  obtain ⟨vf,vs⟩ := eqs v hv
  obtain ⟨wf,ws⟩ := eqs w hw
  have h2 : v 2 = w 2 := by
    apply Nat.cast_injective (R:=ℤ)
    apply mul_left_cancel₀ (by exact_mod_cast dp.ne' : (D:ℤ)≠0)
    rw [h0,h1] at vs
    linear_combination ws-vs
  have h3 : v 3 = w 3 := by
    apply Nat.cast_injective (R:=ℤ)
    apply mul_left_cancel₀ an
    rw [h1,h2] at vf
    linear_combination wf-vf
  funext j
  fin_cases j <;> assumption

/-- A fixed divisor parameter has only the permitted logarithmic product
region count of side quadruples. -/
theorem side_equations_product_count (S : Finset (Fin 4 → ℕ)) (A B C D P : ℕ)
    (dp : 0 < D) (a : ℤ) (an : a ≠ 0) (cop : C.Coprime D)
    (primitive : ∀ v ∈ S, (v 0).Coprime (v 1))
    (positive : ∀ v ∈ S, 0 < v 0 ∧ 0 < v 1)
    (product : ∀ v ∈ S, v 0*v 1 ≤ P)
    (eqs : ∀ v ∈ S, (A:ℤ)*v 1-(B:ℤ)*v 2=a*v 3 ∧ (C:ℤ)*v 1-(D:ℤ)*v 2=a*v 0) :
    S.card*D ≤ (P.log2+1)*(64*P+4*D) := by
  classical
  let project := fun v : Fin 4 → ℕ => (v 0,v 1)
  have count := primitive_congruence_product_count (S.image project) P D dp a C cop.isCoprime
    (by intro p hp; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp; exact primitive v hv)
    (by intro p hp; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp; exact positive v hv)
    (by intro p hp; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp; exact product v hv)
    (by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      refine ⟨-(v 2:ℤ),?_⟩
      dsimp only [project]
      linear_combination -(eqs v hv).2)
  rw [Finset.card_image_iff.mpr (side_equations_projection_injective A B C D dp a an S eqs)] at count
  exact count

/-- The signed integer divisors cost at most twice the ordinary divisor
count. Zero is excluded automatically when the dividend is nonzero. -/
theorem signed_divisor_card (T : Finset ℤ) (h : ℤ) (hn : h ≠ 0)
    (divides : ∀ a ∈ T, a ∣ h) : T.card ≤ 2*h.natAbs.divisors.card := by
  classical
  let ds := h.natAbs.divisors
  have cover : T ⊆ (ds.image (fun n : ℕ => (n:ℤ))) ∪ (ds.image (fun n : ℕ => -(n:ℤ))) := by
    intro a ha
    have mem : a.natAbs ∈ ds := Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr (divides a ha),Nat.ne_of_gt (Int.natAbs_pos.mpr hn)⟩
    by_cases pos : 0 ≤ a
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.natAbs,mem,by simp [abs_of_nonneg pos]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.natAbs,mem,by simp [abs_of_neg (lt_of_not_ge pos)]⟩)
  calc
    T.card ≤ _ := Finset.card_le_card cover
    _ ≤ (ds.image (fun n : ℕ => (n:ℤ))).card+(ds.image (fun n : ℕ => -(n:ℤ))).card := Finset.card_union_le _ _
    _ ≤ ds.card+ds.card := Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by dsimp only [ds]; omega

/-- Summing the fixed-parameter count over the nonzero signed divisors
loses only the proved divisor function, not an unrestricted parameter range. -/
theorem side_equations_divisor_count (S : Finset (Fin 4 → ℕ)) (A B C D P : ℕ)
    (dp : 0 < D) (cop : C.Coprime D) (hn : (A:ℤ)*D-(B:ℤ)*C ≠ 0)
    (primitive : ∀ v ∈ S, (v 0).Coprime (v 1))
    (positive : ∀ v ∈ S, 0 < v 0 ∧ 0 < v 1)
    (product : ∀ v ∈ S, v 0*v 1 ≤ P)
    (witnesses : ∀ v ∈ S, ∃ a : ℤ, a ≠ 0 ∧ a ∣ (A:ℤ)*D-(B:ℤ)*C ∧
      (A:ℤ)*v 1-(B:ℤ)*v 2=a*v 3 ∧ (C:ℤ)*v 1-(D:ℤ)*v 2=a*v 0) :
    S.card*D ≤ 2*((A:ℤ)*D-(B:ℤ)*C).natAbs.divisors.card*(P.log2+1)*(64*P+4*D) := by
  classical
  let parameter := fun v => if hv : v ∈ S then Classical.choose (witnesses v hv) else 0
  have spec (v) (hv : v ∈ S) : parameter v ≠ 0 ∧ parameter v ∣ (A:ℤ)*D-(B:ℤ)*C ∧
      (A:ℤ)*v 1-(B:ℤ)*v 2=parameter v*v 3 ∧ (C:ℤ)*v 1-(D:ℤ)*v 2=parameter v*v 0 := by
    dsimp only [parameter]
    rw [dif_pos hv]
    exact Classical.choose_spec (witnesses v hv)
  let J := S.image parameter
  have each (a : ℤ) (ha : a ∈ J) : (S.filter (fun v => parameter v=a)).card*D ≤ (P.log2+1)*(64*P+4*D) := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp ha
    have an : a ≠ 0 := eq ▸ (spec v hv).1
    apply side_equations_product_count _ A B C D P dp a an cop
    · intro v hv; exact primitive v (Finset.mem_filter.mp hv).1
    · intro v hv; exact positive v (Finset.mem_filter.mp hv).1
    · intro v hv; exact product v (Finset.mem_filter.mp hv).1
    · intro v hv
      obtain ⟨hs,pa⟩ := Finset.mem_filter.mp hv
      exact pa ▸ (spec v hs).2.2
  have jcount : J.card ≤ 2*((A:ℤ)*D-(B:ℤ)*C).natAbs.divisors.card :=
    signed_divisor_card J _ hn (by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact (spec v hv).2.1)
  have cards := Finset.card_eq_sum_card_image parameter S
  calc
    S.card*D = ∑ a∈J,(S.filter (fun v => parameter v=a)).card*D := by rw [cards,Finset.sum_mul]
    _ ≤ ∑ _a∈J,((P.log2+1)*(64*P+4*D)) := Finset.sum_le_sum each
    _ = J.card*((P.log2+1)*(64*P+4*D)) := by simp
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right ((P.log2+1)*(64*P+4*D)) jcount]

end
end NoFourCircle.Arithmetic
