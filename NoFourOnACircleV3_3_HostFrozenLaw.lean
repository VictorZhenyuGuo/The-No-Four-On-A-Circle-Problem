import NoFourOnACircleV3_3_HostFrozenEntries

/-! # The j = 0 part of the physical frozen-line moment comparison -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance JointPattern.Grid FirstSource TwoColourPopulation PaperScale
open LineRecordTransfer PaperPattern RowConditional ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def density {n host d p} (α β H : ℚ) : Option (line n host d p)→Option (line n host d p)→ℚ
  | none,none => (1-(α/n)*Fintype.card (line n host d p))*(1-(β/n)*Fintype.card (line n host d p))
  | some _,none => α*(1-(β/n)*Fintype.card (line n host d p))
  | none,some _ => β*(1-(α/n)*Fintype.card (line n host d p))
  | some x,some y => α*β*K n host H d x y

def size {α} (x y : Option α) := x.toList.length+y.toList.length

/-- The estimate is simultaneous for all feasible records, including any
specific one- or two-mark choice. The error retains its record probability
scale n^{-s}. -/
theorem frozen_law {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (δ : ℚ)
    (δ0 : 0≤δ) (cap : envelope n E.H 2≤(δ:ℝ)) (rank : 2≤R n)
    (a0 : 0≤E.α) (a1 : E.α≤1) (b0 : 0≤E.β) (b1 : E.β≤1)
    (d p : GridPoint) (hd : d∈dirs (R n))
    (x y : Option (line n host d p)) (feasible : ∀u,x=some u→y≠some u) :
    |recordTable E d p x y-density E.α E.β E.H x y/(n:ℚ)^size x y|≤(3*δ+E.H/n)/(n:ℚ)^size x y := by
  let N : ℚ := Fintype.card (line n host d p)
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have hc : N≤n := by
    have c0 : Fintype.card (line n host d p) = (HostKernel.line n host d p).length := line_card
    dsimp only [N]
    exact_mod_cast c0.le.trans ((HostKernel.line_length_le n host d p).trans (line_choice_count p d (dirs_nonzero d hd)))
  have ent:=physical_entries E law δ cap rank d p hd
  have H0 : 0≤E.H:=by linarith [E.width]
  have diagonal (u : line n host d p) : |recordTable E d p (some u) (some u)-(E.α/n)*(E.β/n)*K n host E.H d u u| ≤E.H/(n:ℚ)^2 := by
    have kh:=HostFrozenLine.diagonal E.H E.width u
    have kpos:=kh.1
    rw [ent.2.2.2,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul a1 b1 b0 (by norm_num : (0:ℚ)≤1)] : E.α*E.β≤1) kh.1).trans (by simpa using kh.2)
  have cmp := common_line_record (recordTable E d p) (E.α/n) (E.β/n) (fun x y=>K n host E.H d x y)
    (δ/n) (δ/n) (δ/(n:ℚ)^2) (E.H/(n:ℚ)^2) (by positivity) (table_total E d p)
    (row E.H E.width) (col E.H E.width) ent.1 ent.2.1 ent.2.2.1 diagonal
  have Hn : 0≤E.H/n:=by positivity
  have one : N*(δ/(n:ℚ)^2)≤δ/n := by
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
  have sep : δ/n+N*(δ/(n:ℚ)^2)+E.H/(n:ℚ)^2≤(3*δ+E.H/n)/n := by
    calc
      _ ≤ (δ/n+δ/n)+E.H/(n:ℚ)^2 := by linarith only [one]
      _ = (2*δ+E.H/n)/n := by field_simp;ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) nn.le
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [size,Option.toList_none,List.length_nil,Nat.add_zero,pow_zero,div_one,density]
      apply cmp.2.2.trans
      change N*(δ/n+δ/n+N*(δ/(n:ℚ)^2)+E.H/(n:ℚ)^2)≤_
      have N0 : 0≤N:=by dsimp only [N];positivity
      calc
        _ ≤ (n:ℚ)*(δ/n+δ/n+δ/n+E.H/(n:ℚ)^2) := mul_le_mul hc (by linarith only [one]) (by positivity) nn.le
        _ = _ := by field_simp;ring
    | some v =>
      simp only [size,Option.toList_none,Option.toList_some,List.length_nil,List.length_cons,Nat.zero_add,pow_one,density]
      rw [show E.β*(1-E.α/n*Fintype.card (line n host d p))/n=E.β/n*(1-E.α/n*Fintype.card (line n host d p)) by ring]
      exact (cmp.2.1 v).trans sep
  | some u =>
    cases y with
    | none =>
      simp only [size,Option.toList_some,Option.toList_none,List.length_nil,List.length_cons,Nat.add_zero,pow_one,density]
      rw [show E.α*(1-E.β/n*Fintype.card (line n host d p))/n=E.α/n*(1-E.β/n*Fintype.card (line n host d p)) by ring]
      exact (cmp.1 u).trans sep
    | some v =>
      have ne : u≠v:=fun eq=>feasible u rfl (congrArg some eq.symm)
      change |recordTable E d p (some u) (some v)-E.α*E.β*K n host E.H d u v/(n:ℚ)^2|≤(3*δ+E.H/n)/(n:ℚ)^2
      rw [show E.α*E.β*K n host E.H d u v/(n:ℚ)^2=(E.α/n)*(E.β/n)*K n host E.H d u v by rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two]]
      exact (ent.2.2.1 u v ne).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end
end NoFourCircle.HostFrozenLine
