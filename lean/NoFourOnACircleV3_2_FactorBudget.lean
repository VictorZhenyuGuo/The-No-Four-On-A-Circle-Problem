import NoFourOnACircleV3_2_LineBudget
/-! # Reordering factors while preserving absolute coefficient costs -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def readEq (P Q : Poly) := ∀ f : Monomial→ℚ,listWeight P f=listWeight Q f

theorem read_trans {P Q Y : Poly} (a : readEq P Q) (b : readEq Q Y) : readEq P Y := fun f=>(a f).trans (b f)
theorem read_assoc (P Q Y : Poly) : readEq (times (times P Q) Y) (times P (times Q Y)) := by rw [times_assoc];exact fun _=>rfl

theorem bilinear (P Q : Poly) (f : Monomial→ℚ) :
    listWeight (times P Q) f=listWeight P (fun x=>listWeight Q (fun y=>f (mulMon x y))) := by
  unfold times
  rw [distribute]
  simp [listWeight,Function.comp_def]

theorem read_comm (P Q : Poly) : readEq (times P Q) (times Q P) := by
  intro f
  rw [bilinear,bilinear,swap_lists]
  apply congrArg (listWeight Q)
  funext y
  apply congrArg (listWeight P)
  funext x
  simp [mulMon,mul_comm,Finset.union_comm]

theorem read_mul {P Q Y Z : Poly} (p : readEq P Y) (q : readEq Q Z) :
    readEq (times P Q) (times Y Z) := by
  intro f
  rw [bilinear,bilinear,p]
  congr 1
  funext x
  exact q _

theorem read_swap (P Q Y : Poly) : readEq (times P (times Q Y)) (times Q (times P Y)) := by
  rw [←times_assoc,←times_assoc]
  exact read_mul (read_comm P Q) (fun _=>rfl)

theorem read_cost {P Q : Poly} (h : readEq P Q) (n : ℕ) : cost P n=cost Q n := h (cash n)

def chains (L : List Poly) (Q : Poly) := L.foldr times Q

theorem chains_degree (L : List Poly) (Q : Poly) (r g : ℕ) (small : bounded Q r)
    (one : ∀T∈L,bounded T g) : bounded (chains L Q) (r+g*L.length) := by
  induction L with
  | nil => simpa [chains] using small
  | cons x xs ih =>
    have prev:=ih (fun y hy=>one y (List.mem_cons_of_mem x hy))
    have val:=times_degree (one x List.mem_cons_self) prev
    simpa only [chains,List.foldr_cons,List.length_cons,Nat.mul_succ,Nat.add_comm g,Nat.add_assoc] using val

theorem chain_budget (n : ℕ) (L : List Poly) (Q : Poly) (r g b : ℕ) (small : bounded Q r)
    (one : ∀T∈L,bounded T g) (cap : r+g*L.length≤b) (u : ℚ) (u0 : 0≤u)
    (step : ∀T∈L,∀V : Poly,bounded V b→cost (times T V) n≤u*cost V n) :
    cost (chains L Q) n≤u^L.length*cost Q n := by
  induction L with
  | nil => simp [chains]
  | cons t ts ih =>
    have sizes:=fun z hz=>one z (List.mem_cons_of_mem t hz)
    have old:=ih sizes (by simp only [List.length_cons,Nat.mul_succ] at cap;omega)
      (fun z hz=>step z (List.mem_cons_of_mem t hz))
    have boundedTail : bounded (chains ts Q) b := by
      intro z hz
      have h:=chains_degree ts Q r g small sizes z hz
      simp only [List.length_cons,Nat.mul_succ] at cap
      omega
    have add:=step t List.mem_cons_self _ boundedTail
    exact add.trans ((mul_le_mul_of_nonneg_left old u0).trans_eq (by simp [pow_succ];ring))

end
end NoFourCircle.ThirdLayer.FixedOrder
