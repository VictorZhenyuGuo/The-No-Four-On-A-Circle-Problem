import NoFourOnACircleV3_2_SecondGraph
import Mathlib.Data.List.Perm.Subperm

/-! # Weighted degree clipping before the second matching -/
namespace NoFourCircle.SecondMatching
open FiniteTypedHypergraph NibbleProcess NibbleSchedule NibbleScale
open CheckedRound

def weightLoad (G : FiniteTypedHypergraph) (base : List G.Edge) (U : G.Edge→ℚ) (v : G.Vertex) :=
  meanLoad base U (fun e=>decide (v∈G.verticesOf e))

/-- Clip a site whenever any of its incident resources exceeds its raw
weighted cap. All comparisons use the degrees before any deletion. -/
def clipSites (G : FiniteTypedHypergraph) (base : List G.Edge) (U : G.Edge→ℚ)
    (bound : G.Vertex→ℚ) :=
  base.filter (fun e=>(G.verticesOf e).all (fun v=>decide (weightLoad G base U v≤bound v)))

private theorem load_filter (G : FiniteTypedHypergraph) (base : List G.Edge) (U : G.Edge→ℚ)
    (v : G.Vertex) (keep : G.Edge→Bool) (un : ∀e,0≤U e) :
    weightLoad G (base.filter keep) U v ≤ weightLoad G base U v := by
  induction base with
  | nil => rfl
  | cons a xs ih =>
    cases ha : keep a with
    | false =>
      change weightLoad G ((a::xs).filter keep) U v≤(if _ then U a else 0)+weightLoad G xs U v
      rw [List.filter_cons_of_neg (by simp [ha])]
      split <;> linarith [un a]
    | true =>
      change weightLoad G ((a::xs).filter keep) U v≤(if _ then U a else 0)+weightLoad G xs U v
      rw [List.filter_cons_of_pos ha]
      change (if _ then _ else _)+weightLoad G (xs.filter keep) U v≤(if _ then _ else _)+weightLoad G xs U v
      exact add_le_add_right ih _

theorem clipped_load (G : FiniteTypedHypergraph) (base : List G.Edge) (U : G.Edge→ℚ)
    (bound : G.Vertex→ℚ) (un : ∀e,0≤U e) (bn : ∀v,0≤bound v) (v : G.Vertex) :
    weightLoad G (clipSites G base U bound) U v≤bound v := by
  by_cases ok : weightLoad G base U v≤bound v
  · exact (load_filter G base U v _ un).trans ok
  · have none (e) (he : e∈clipSites G base U bound) : v∉G.verticesOf e := by
      intro mem
      exact ok (of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp he).2 v mem))
    have zero : weightLoad G (clipSites G base U bound) U v=0 := by
      unfold weightLoad meanLoad
      apply List.sum_eq_zero
      rintro y hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
      simp [none e he]
    exact zero ▸ bn v

private theorem divide_load (G : FiniteTypedHypergraph) (xs : List G.Edge) (U : G.Edge→ℚ) (v : G.Vertex)
    (W : ℚ) : meanLoad xs (fun e=>U e/W) (fun e=>decide (v∈G.verticesOf e))=weightLoad G xs U v/W := by
  induction xs with
  | nil => simp [meanLoad,weightLoad]
  | cons e xs ih =>
    change (if _ then _ else _)+meanLoad xs _ _=((if _ then _ else _)+weightLoad G xs U v)/W
    rw [ih,add_div]
    by_cases mem : v∈G.verticesOf e <;> simp [mem]

/-- With D₂=(1+2σ)n/W, the preclipped graph satisfies all mean budgets
for the simultaneous thinning tail. -/
theorem clipped_thinning_tail (G : FiniteTypedHypergraph) (base : List G.Edge)
    (U : G.Edge→ℚ) (W n σ : ℚ) (wp : 0<W) (np : 0≤n) (hs : 0≤σ ∧ σ≤1)
    (θ : G.VertexType→ℚ) (θmin : ℚ) (tp : 0≤θmin)
    (floor : ∀i,θmin≤θ i) (weights : ∀e,0≤U e ∧ U e≤W) :
    let D := (1+2*σ)*n/W
    let bound := fun v=>(1+σ)*θ (G.vertexType v)*n
    let p := fun e=>U e/W
    let valid := fun e=>show 0≤p e ∧ p e≤1 from
      ⟨div_nonneg (weights e).1 wp.le,(div_le_one wp).mpr (weights e).2⟩
    let tree := randomSubset (clipSites G base U bound) p valid
    ((tree.expect (fun ys=>indicator (!(degreePass G θ D ys)))):ℝ) ≤
      (G.vertexCount:ℝ)*Real.exp (-(σ:ℝ)^2*((θmin:ℝ)*n/W)/8) := by
  let D := (1+2*σ)*n/W
  let bound := fun v=>(1+σ)*θ (G.vertexType v)*n
  let u := fun v=>θ (G.vertexType v)*n/W
  let xs := clipSites G base U bound
  let p := fun e=>U e/W
  have val e : 0≤p e ∧ p e≤1 := ⟨div_nonneg (weights e).1 wp.le,(div_le_one wp).mpr (weights e).2⟩
  have non (i) := tp.trans (floor i)
  have bpos v : 0≤bound v := by dsimp [bound];exact mul_nonneg (mul_nonneg (by linarith [hs.1]) (non _)) np
  have per v := clipped_load G base U bound (fun e=>(weights e).1) bpos v
  have budget v : meanLoad xs p (fun e=>decide (v∈G.verticesOf e))≤(1+σ)*u v := by
    rw [divide_load]
    have t := div_le_div_of_nonneg_right (per v) wp.le
    simpa only [u,xs,bound,mul_assoc,mul_div_assoc] using t
  have cap (ys) : degreePass G θ D ys=degreeCheck (⟨[],ys⟩ : State G) (fun v=>(1+2*σ)*u v) := by
    unfold degreePass;congr 1;funext v;dsimp [D,u];ring
  have total := simultaneous_clipped_degrees G xs p val σ (θmin*n/W) u hs
    (div_nonneg (mul_nonneg tp np) wp.le)
    (fun v=>div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (floor _) np) wp.le) budget
  change ((Draw.expect (fun ys=>indicator (!(degreePass G θ D ys))) (randomSubset xs p val)):ℝ)≤_
  simp only [cap]
  push_cast at total
  exact total

end NoFourCircle.SecondMatching
