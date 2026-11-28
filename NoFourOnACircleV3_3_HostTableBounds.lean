import NoFourOnACircleV3_3_HostTableRectangles
import NoFourOnACircleV3_3_HostPhysicalSupport

namespace NoFourCircle.HostFrozenLine
open FirstSource RootTestGeometry RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

theorem formal_entry_upper {c n host} (E : HostPopulation.Construction c n host) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) (d p : GridPoint) (x y : Option (line n host d p)) :
    0≤atom E.α E.β E.H x y ∧ atom E.α E.β E.H x y≤(E.H/(n:ℚ))^(size x y) := by
  have np : 0<(n:ℚ):=by exact_mod_cast E.positive
  have H1 : 1≤E.H:=by linarith only [E.width]
  have K' (u v : line n host d p) : 0≤K n host E.H d u v ∧ K n host E.H d u v≤E.H := by
    unfold K;split
    · exact HostKernel.host_kernel_bounds n host E.width _ _ _
    · exact ⟨zero_le_one,H1⟩
  cases x with
  | none=>cases y with
    | none=>simp [atom,size]
    | some v=>simpa only [atom,size,Option.toList_some,Option.toList_none,List.length_nil,List.length_cons,Nat.zero_add,pow_one] using
        And.intro (div_nonneg b.1 np.le) (div_le_div_of_nonneg_right (b.2.trans H1) np.le)
  | some u=>cases y with
    | none=>simpa only [atom,size,Option.toList_some,Option.toList_none,List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero,pow_one] using
        And.intro (div_nonneg a.1 np.le) (div_le_div_of_nonneg_right (a.2.trans H1) np.le)
    | some v=>
      change 0≤(E.α/n)*(E.β/n)*K n host E.H d u v ∧ _≤(E.H/n)^2
      constructor
      · exact mul_nonneg (mul_nonneg (div_nonneg a.1 np.le) (div_nonneg b.1 np.le)) (K' u v).1
      · change (E.α/n)*(E.β/n)*K n host E.H d u v≤(E.H/n)^2
        rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two,div_mul_div_comm]
        apply div_le_div_of_nonneg_right _ (mul_nonneg np.le np.le)
        calc E.α*E.β*K n host E.H d u v≤(1:ℚ)*1*E.H:=mul_le_mul (mul_le_mul a.2 b.2 b.1 zero_le_one) (K' u v).2 (K' u v).1 (by norm_num)
             _≤E.H*E.H:=by nlinarith [H1]


theorem rectangle_upper {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host)
    (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) (r : ι→Demand n host) (D : Table r) :
    (∑F : Table r,if pinsHold r D F then tableLaw r E.α E.β E.H F else 0)≤
      (E.H/(n:ℚ))^(∑k,size (D k).1 (D k).2) := by
  rw [rectangle_mass r E.α E.β E.H E.width,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun k _=>(formal_entry_upper E a b (r k).d (r k).p (D k).1 (D k).2).1)
    (fun k _=>(formal_entry_upper E a b (r k).d (r k).p (D k).1 (D k).2).2)

/-- Every complete independent host record is a nonnegative subevent of
its positive-label cylinder, uniformly in the surviving line length. -/
theorem independent_bounds {n host} (α β H : ℚ) (np : 0<n) (hh : 2<H)
    (ai : 0≤α ∧ α≤1) (bi : 0≤β ∧ β≤1) (r : Demand n host)
    (nz : r.d.x≠0 ∨ r.d.y≠0) :
    0 ≤ independent r α β H ∧ independent r α β H≤atom α β H r.first r.second := by
  let N : ℚ:=Fintype.card (line n host r.d r.p)
  have nn : (0:ℚ)<n:=by exact_mod_cast np
  have len : N≤(n:ℚ) := by
    dsimp only [N]
    exact_mod_cast (show Fintype.card (line n host r.d r.p)≤n by
      rw [line_card]
      exact (HostKernel.line_length_le n host r.d r.p).trans (line_choice_count r.p r.d nz))
  have comp (γ : ℚ) (h : 0≤γ ∧ γ≤1) : 0≤1-(γ/n)*N ∧ 1-(γ/n)*N≤1 := by
    have u : γ*N≤N:=mul_le_of_le_one_left (Nat.cast_nonneg _) h.2
    constructor
    · rw [div_mul_eq_mul_div]
      exact sub_nonneg.mpr ((div_le_one nn).mpr (u.trans len))
    · exact sub_le_self _ (mul_nonneg (div_nonneg h.1 nn.le) (Nat.cast_nonneg _))
  have a:=comp α ai
  have b:=comp β bi
  have kernel (u v : line n host r.d r.p) : 0≤K n host H r.d u v := by
    unfold K;split
    · exact (HostKernel.host_kernel_bounds n host hh _ _ _).1
    · exact zero_le_one
  cases x : r.first with
  | none =>
    cases y : r.second with
    | none =>
      simpa [independent,density,x,y,size,atom,N] using And.intro (mul_nonneg a.1 b.1) ((mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul _))
    | some v =>
      simpa [independent,density,x,y,size,atom,N] using And.intro (div_nonneg (mul_nonneg bi.1 a.1) nn.le) (div_le_div_of_nonneg_right (mul_le_of_le_one_right bi.1 a.2) nn.le)
  | some u =>
    cases y : r.second with
    | none =>
      simpa [independent,density,x,y,size,atom,N] using And.intro (div_nonneg (mul_nonneg ai.1 b.1) nn.le) (div_le_div_of_nonneg_right (mul_le_of_le_one_right ai.1 b.2) nn.le)
    | some v =>
      have eq : independent r α β H=atom α β H r.first r.second := by
        simp only [independent,density,x,y,size,Option.toList_some,List.length_cons,List.length_nil,Nat.zero_add,atom]
        ring
      rw [eq,x,y]
      refine ⟨?_,le_rfl⟩
      exact mul_nonneg (mul_nonneg (div_nonneg ai.1 nn.le) (div_nonneg bi.1 nn.le)) (kernel u v)

end
end NoFourCircle.HostFrozenLine
