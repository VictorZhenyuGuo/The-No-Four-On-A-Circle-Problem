import NoFourOnACircleV3_2_OrdinaryTrialMass

/-! # Marginals and the formal double-label diagonal of a line table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem marginal_total {β : Type*} [Fintype β] (n : ℕ) (a : ℚ) : (∑x : Option β,marginal n a x)=1 := by
  simp [Fintype.sum_option,marginal];ring

/-- The marginal of either specific label has exactly the one-point law.
Both the empty and the occupied case hold on every physical line. -/
theorem formal_marginal {n} (d p : Site) (α β H : ℚ) (hh : 2<H) (x : Option (line n (point d) (point p))) :
    (∑y,independent (atLine d p x y) α β H)=marginal n α x ∧
    (∑y,independent (atLine d p y x) α β H)=marginal n β x := by
  let L:=line n (point d) (point p)
  have r (u : L) : (∑v : L,α*β*K n H (point d) u v/(n:ℚ)^2)=(α*β/(n:ℚ)^2)*(Fintype.card L) := by
    calc _ = ∑v : L,(α*β/(n:ℚ)^2)*K n H (point d) u v:=Finset.sum_congr rfl (fun _ _=>by ring)
         _ = _ :=by rw [←Finset.mul_sum,row H hh u]
  have c (u : L) : (∑v : L,α*β*K n H (point d) v u/(n:ℚ)^2)=(α*β/(n:ℚ)^2)*(Fintype.card L) := by
    calc _ = ∑v : L,(α*β/(n:ℚ)^2)*K n H (point d) v u:=Finset.sum_congr rfl (fun _ _=>by ring)
         _ = _ :=by rw [←Finset.mul_sum,col H hh u]
  cases x with
  | none =>
    constructor <;> rw [Fintype.sum_option] <;>
      simp [atLine,independent,FrozenLine.density,marginal,size] <;> ring
  | some u=>
    constructor <;> rw [Fintype.sum_option] <;> simp only [atLine,independent,FrozenLine.density,size,marginal,
      Option.toList_none,Option.toList_some,List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero,pow_one] <;>
      first | rw [r u];ring | rw [c u];ring

theorem table_norm {n : ℕ} (d p : Site) (α β H : ℚ) (hh : 2<H) :
    (∑x : Option (line n (point d) (point p)),∑y,independent (atLine d p x y) α β H)=1 := by
  simp_rw [fun x=>(formal_marginal d p α β H hh x).1];exact marginal_total n α

def slotConstraint {L : Type*} (a b : Option L) (x y : Option L) :=
  (∀u,a=some u→x=some u) ∧ (∀v,b=some v→y=some v)

/-- Exact probability for any rectangle of positive first/second tag
conditions, including a doubly prescribed site. -/
theorem positive_rectangle {n} (d p : Site) (α β H : ℚ) (hh : 2<H) (a b : Option (line n (point d) (point p))) :
    (∑x,∑y,if slotConstraint a b x y then independent (atLine d p x y) α β H else 0)=FrozenLine.atom α β H a b := by
  let L:=line n (point d) (point p)
  have fix (w : L) (a : Option L) : (∀u,some w=some u→a=some u) ↔ a=some w:=by simp
  have vac (a : Option L) : ∀u,(none : Option L)=some u→a=some u:=by simp
  cases a with
  | none=>cases b with
    | none=>
      have h (x y : Option L) : slotConstraint none none x y:=⟨vac _,vac _⟩
      simp only [if_pos (h _ _)];exact table_norm d p α β H hh
    | some v=>
      have h (x y : Option L) : slotConstraint none (some v) x y ↔ y=some v:=by rw [slotConstraint,fix];exact and_iff_right (vac _)
      simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact (formal_marginal d p α β H hh (some v)).2
  | some u=>
    rw [Finset.sum_eq_single (some u)]
    · cases b with
      | none=>
        have h (y : Option L) : slotConstraint (some u) none (some u) y:=⟨(fix ..).mpr rfl,vac _⟩
        simp only [if_pos (h _)];exact (formal_marginal d p α β H hh (some u)).1
      | some v=>
        have h (y : Option L) : slotConstraint (some u) (some v) (some u) y ↔ y=some v:=by simp [slotConstraint]
        simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        change α*β*K n H (point d) u v/(n:ℚ)^2=(α/n)*(β/n)*K n H (point d) u v
        ring
    · intro x _ neq;apply Finset.sum_eq_zero;intro y _;exact if_neg (fun h=>neq (h.1 u rfl))
    · exact fun z=>(z (Finset.mem_univ _)).elim

end
end NoFourCircle.ThirdLayer.MergedRootLines
