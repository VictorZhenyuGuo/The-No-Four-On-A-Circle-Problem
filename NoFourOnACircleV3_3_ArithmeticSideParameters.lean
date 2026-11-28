import NoFourOnACircleV3_3_ArithmeticSideElimination

/-! # Eleven normalized factors in the HK parameter sums

The common factor is omitted. Coordinate order is
`e0,e1,e2,e3,e4,e01,e03,e12,e23,e024,e134`.
-/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

abbrev SideParameters := Fin 11 → ℕ

namespace SideParameters

def labels : Fin 11 → Finset (Fin 5) :=
  ![{0},{1},{2},{3},{4},{0,1},{0,3},{1,2},{2,3},{0,2,4},{1,3,4}]

def Positive (v : SideParameters) : Prop := ∀ i, 0 < v i

def Coprime (v : SideParameters) : Prop := ∀ i j,
  ¬ labels i ⊆ labels j → ¬ labels j ⊆ labels i → Nat.Coprime (v i) (v j)

def Relations (v : SideParameters) : Prop :=
  v 0*v 5*v 6+v 2*v 7*v 8=v 4*v 10 ∧
  v 1*v 5*v 7+v 3*v 6*v 8=v 4*v 9

def Good (v : SideParameters) : Prop := Positive v ∧ Coprime v ∧ Relations v

def area (v : SideParameters) : Fin 5 → ℕ :=
  ![v 0*v 5*v 6*v 9, v 1*v 5*v 7*v 10, v 2*v 7*v 8*v 9,
    v 3*v 6*v 8*v 10, v 4*v 9*v 10]

def weight (v : SideParameters) : ℝ := 1/((v 1:ℝ)*v 3*v 4*(v 10:ℝ)^2)

def core (v : SideParameters) : Fin 6 → ℕ := ![v 0,v 1,v 2,v 3,v 9,v 10]

def sides (v : SideParameters) : Fin 4 → ℕ := ![v 5,v 6,v 7,v 8]

def ofFactors (e : Finset (Fin 5) → ℕ) : SideParameters := fun i => e (labels i)

/-- Positive HK factors give actual good normalized parameters. -/
theorem good_ofFactors (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (coprime : ∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b))
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1)
    (even : d 0+d 2=d 4) (odd : d 1+d 3=d 4) : Good (ofFactors e) := by
  refine ⟨fun i => ep _,fun i j => coprime _ _,?_⟩
  exact quadrilateral_factor_relations d e ep reconstruct support even odd

/-- Reinsert the omitted common factor to recover the actual areas. -/
theorem area_ofFactors (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1) (i : Fin 5) :
    d i=area (ofFactors e) i*e Finset.univ := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := quadrilateral_factor_products d e reconstruct support
  fin_cases i <;> assumption

/-- Fixing the six core and four side factors determines the last factor
by the second positive area relation. -/
theorem ext_of_core_sides {v w : SideParameters} (wp : Positive w)
    (vr : Relations v) (wr : Relations w) (hc : core v=core w) (hs : sides v=sides w) : v=w := by
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  have c3 := congrFun hc 3
  have c4 := congrFun hc 4
  have c5 := congrFun hc 5
  have s0 := congrFun hs 0
  have s1 := congrFun hs 1
  have s2 := congrFun hs 2
  have s3 := congrFun hs 3
  change v 0 = w 0 at c0
  change v 1 = w 1 at c1
  change v 2 = w 2 at c2
  change v 3 = w 3 at c3
  change v 9 = w 9 at c4
  change v 10 = w 10 at c5
  change v 5 = w 5 at s0
  change v 6 = w 6 at s1
  change v 7 = w 7 at s2
  change v 8 = w 8 at s3
  have h4 : v 4 = w 4 := by
    apply Nat.mul_right_cancel (wp 9)
    have a := vr.2
    have b := wr.2
    rw [c1,c3,c4,s0,s1,s2,s3] at a
    exact a.symm.trans b
  funext i
  fin_cases i <;> assumption

/-- The two reduced relations express both pairs of triangle areas as the
same total quadrilateral area. -/
theorem area_relations (v : SideParameters) (h : Relations v) :
    area v 0+area v 2=area v 4 ∧ area v 1+area v 3=area v 4 := by
  constructor
  · dsimp [area]
    nlinarith only [congrArg (fun n : ℕ => n*v 9) h.1]
  · dsimp [area]
    nlinarith only [congrArg (fun n : ℕ => n*v 10) h.2]

theorem core_eq_iff (v : SideParameters) (c : Fin 6 → ℕ) : core v=c ↔
    v 0=c 0 ∧ v 1=c 1 ∧ v 2=c 2 ∧ v 3=c 3 ∧ v 9=c 4 ∧ v 10=c 5 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4,congrFun h 5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    funext i
    fin_cases i <;> assumption

theorem area_pos (v : SideParameters) (h : Positive v) (j : Fin 5) : 0 < area v j := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9; have h10 := h 10
  fin_cases j <;> dsimp [area] <;> positivity

theorem area_le_total (v : SideParameters) (h : Relations v) (j : Fin 5) : area v j ≤ area v 4 := by
  obtain ⟨even,odd⟩ := area_relations v h
  fin_cases j
  · change area v 0 ≤ area v 4; omega
  · change area v 1 ≤ area v 4; omega
  · change area v 2 ≤ area v 4; omega
  · change area v 3 ≤ area v 4; omega
  · rfl

theorem coordinate_dvd_area (v : SideParameters) (i : Fin 11) : ∃ j : Fin 5, v i ∣ area v j := by
  fin_cases i
  · exact ⟨0,⟨v 5*v 6*v 9,by dsimp [area];ring⟩⟩
  · exact ⟨1,⟨v 5*v 7*v 10,by dsimp [area];ring⟩⟩
  · exact ⟨2,⟨v 7*v 8*v 9,by dsimp [area];ring⟩⟩
  · exact ⟨3,⟨v 6*v 8*v 10,by dsimp [area];ring⟩⟩
  · exact ⟨4,⟨v 9*v 10,by dsimp [area];ring⟩⟩
  · exact ⟨0,⟨v 0*v 6*v 9,by dsimp [area];ring⟩⟩
  · exact ⟨0,⟨v 0*v 5*v 9,by dsimp [area];ring⟩⟩
  · exact ⟨1,⟨v 1*v 5*v 10,by dsimp [area];ring⟩⟩
  · exact ⟨2,⟨v 2*v 7*v 9,by dsimp [area];ring⟩⟩
  · exact ⟨4,⟨v 4*v 10,by dsimp [area];ring⟩⟩
  · exact ⟨4,⟨v 4*v 9,by dsimp [area];ring⟩⟩

theorem coordinate_le_total (v : SideParameters) (h : Good v) (i : Fin 11) : v i ≤ area v 4 := by
  obtain ⟨j,dv⟩ := coordinate_dvd_area v i
  exact (Nat.le_of_dvd (area_pos v h.1 j) dv).trans (area_le_total v h.2.2 j)

/-- The core determinant whose nonzero signed divisors parameterize sides. -/
def coreDet (c : Fin 6 → ℕ) : ℤ := (c 0:ℤ)*c 2*(c 4)^2-(c 1:ℤ)*c 3*(c 5)^2

theorem elimination (v : SideParameters) (good : Good v)
    (nonsym1 : area v 2 ≠ area v 1) (nonsym2 : area v 2 ≠ area v 3) :
    ∃ a : ℤ, a ≠ 0 ∧ a ∣ coreDet (core v) ∧ coreDet (core v) ≠ 0 ∧
      ((v 0*v 9:ℕ):ℤ)*v 6-((v 1*v 10:ℕ):ℤ)*v 7=a*v 8 ∧
      ((v 3*v 10:ℕ):ℤ)*v 6-((v 2*v 9:ℕ):ℤ)*v 7=a*v 5 := by
  have ns1 : (v 2*v 9)*v 7*v 8 ≠ (v 1*v 10)*v 5*v 7 := by
    intro eq; apply nonsym1; dsimp [area]; nlinarith only [eq]
  have ns2 : (v 2*v 9)*v 7*v 8 ≠ (v 3*v 10)*v 6*v 8 := by
    intro eq; apply nonsym2; dsimp [area]; nlinarith only [eq]
  have balance : (v 5:ℤ)*(((v 0*v 9:ℕ):ℤ)*v 6-((v 1*v 10:ℕ):ℤ)*v 7)=
      (v 8:ℤ)*(((v 3*v 10:ℕ):ℤ)*v 6-((v 2*v 9:ℕ):ℤ)*v 7) := by
    have r1 := congrArg (Nat.cast : ℕ → ℤ) good.2.2.1
    have r2 := congrArg (Nat.cast : ℕ → ℤ) good.2.2.2
    push_cast at r1 r2 ⊢
    linear_combination (v 9:ℤ)*r1-(v 10:ℤ)*r2
  obtain ⟨a,an,ad,hn,first,second⟩ := side_divisor_elimination
    (v 0*v 9) (v 1*v 10) (v 3*v 10) (v 2*v 9) (v 5) (v 6) (v 7) (v 8) (good.1 5)
    (good.2.1 5 8 (by decide) (by decide)) (good.2.1 6 7 (by decide) (by decide)) balance ns1 ns2
  have eq : (((v 0*v 9:ℕ):ℤ)*((v 2*v 9:ℕ):ℤ)-((v 1*v 10:ℕ):ℤ)*((v 3*v 10:ℕ):ℤ))=coreDet (core v) := by
    dsimp [coreDet,core]; ring
  exact ⟨a,an,eq ▸ ad,eq ▸ hn,first,second⟩

end SideParameters

end
end NoFourCircle.Arithmetic
