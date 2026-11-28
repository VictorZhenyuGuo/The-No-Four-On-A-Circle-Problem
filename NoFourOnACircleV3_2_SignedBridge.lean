import NoFourOnACircleV3_2_ConcreteRecords

/-! # Real finite-pattern errors for signed old-site polynomials -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open FirstSource TwoColourPopulation FixedOrder RootTestVariance RowConditional
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The cylinder on sets of physical sites and the list indicator on the
same sampled population have exactly the same probability. -/
theorem physical_average {n : ℕ} (E : Experiment n) (I Q : Finset ThirdLayer.Site) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I Q =
      E.law.average (fun o=>occurs (I.toList.map point) o.1*occurs (Q.toList.map point) o.2) := by
  have eq (A : Finset ThirdLayer.Site) (g : List GridPoint) :
      occurs (A.toList.map point) g=(if ∀x∈A,x∈g.map loc then 1 else 0) := by
    have mem (x : ThirdLayer.Site) : point x∈g ↔ x∈g.map loc := by
      constructor
      · intro h;exact List.mem_map.mpr ⟨point x,h,rfl⟩
      · rintro h;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact hp
    simp [occurs,mem]
  change (∑i∈E.atoms,@ite ℚ ((∀x∈I,x∈E.first i) ∧ (∀x∈Q,x∈E.second i)) (Classical.propDecidable _) (E.law.mass i) 0)=_
  unfold Population.average Experiment.atoms
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [eq,eq]
  change (if 0<E.law.mass j then (@ite ℚ ((∀x∈I,x∈E.first j) ∧ (∀x∈Q,x∈E.second j))
      (Classical.propDecidable _) (E.law.mass j) 0) else 0)=
    E.law.mass j*((if ∀x∈I,x∈E.first j then 1 else 0)*(if ∀x∈Q,x∈E.second j then 1 else 0))
  by_cases pos : 0<E.law.mass j
  · rw [if_pos pos]
    by_cases a : ∀x∈I,x∈E.first j
    · by_cases b : ∀x∈Q,x∈E.second j
      · rw [if_pos ⟨a,b⟩,if_pos a,if_pos b,mul_one,mul_one]
      · rw [if_neg (fun h=>b h.2),if_pos a,if_neg b,mul_zero,mul_zero]
    · rw [if_neg (fun h=>a h.1),if_neg a,zero_mul,mul_zero]
  · have z:=le_antisymm (le_of_not_gt pos) (E.law.nonneg j)
    simp [z]

def envelope (n : ℕ) (H : ℝ) (t : ℕ) : ℝ :=
  (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2)))

theorem envelope_mono (n : ℕ) {H : ℝ} (hp : 2<H) : Monotone (envelope n H) := by
  intro t k h
  have a : (t:ℝ)≤k := by exact_mod_cast h
  have zp : 0≤(t:ℝ) := Nat.cast_nonneg _
  have lh : 1≤(H+2)*((t:ℝ)+2) := by nlinarith only [hp,zp,mul_nonneg (show 0≤H by linarith only [hp]) zp]
  have step := mul_le_mul_of_nonneg_left (add_le_add_left a (2:ℝ)) (show 0≤H+2 by linarith only [hp])
  unfold envelope
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left a (1:ℝ)) (by norm_num : (0:ℝ)≤66))
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one lh) step) (Real.log_nonneg lh) (by positivity)

theorem signed_error (n : ℕ) (P : Poly) (A B : Finset ThirdLayer.Site→Finset ThirdLayer.Site→ℚ) (e : ℝ)
    (bound : ∀t∈P, ((|A t.first t.second-B t.first t.second|:ℚ):ℝ)≤e/(n:ℝ)^(charge t)) :
    ((|predicted P A-predicted P B|:ℚ):ℝ)≤e*(cost P n:ℝ) := by
  induction P with
  | nil => simp [predicted,cost]
  | cons t P ih =>
    have old:=ih (fun u hu=>bound u (List.mem_cons_of_mem t hu))
    have head:=mul_le_mul_of_nonneg_left (bound t List.mem_cons_self) (abs_nonneg (t.coeff:ℝ))
    have triangle := (Rat.cast_le (K:=ℝ)).mpr (abs_add_le
      (t.coeff*(A t.first t.second-B t.first t.second)) (predicted P A-predicted P B))
    have split : predicted (t::P) A-predicted (t::P) B =
        t.coeff*(A t.first t.second-B t.first t.second)+(predicted P A-predicted P B) := by
      simp only [predicted,List.map_cons,List.sum_cons];ring
    rw [split]
    apply triangle.trans
    simp only [abs_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_abs] at *
    change _≤e*((|t.coeff|/(n:ℚ)^charge t+cost P n:ℚ):ℝ)
    push_cast
    push_cast at head old
    exact (add_le_add head old).trans_eq (by ring)

end
end NoFourCircle.ThirdLayer.PopulationTransfer
