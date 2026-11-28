import NoFourOnACircleV3_2_SecondParameters
import NoFourOnACircleV3_2_WeightedSecond

/-! # Conditional second-layer law with all four kernel weights

The finite retention probabilities are rational. The matching itself
uses the real input degree and the original real type factors. -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale SecondMatching
noncomputable section

def specials : List (ℤ×ℤ) := [(1,0),(0,1),(1,1),(1,-1)]
def gridPoint (a : ℤ×ℤ) : GridPoint := ⟨a.1,a.2⟩

def rootFactor {n : ℕ} (H : ℚ) (old : Finset (Site n)) (p : Site n) (d : ℤ×ℤ) :=
  match partner old d p with
  | none => (1:ℚ)
  | some u => AxisAssignments.AllLine.gridKernel n H (gridPoint (coordinates p)) (gridPoint d) (gridPoint (coordinates u))

def rootWeight {n : ℕ} (H : ℚ) (old : Finset (Site n)) (p : Site n) :=
  Nibble.product (specials.map (rootFactor H old p))

theorem root_bound {n : ℕ} (H : ℚ) (hp : 2<H) (old : Finset (Site n)) (p : Site n) :
    0≤rootWeight H old p ∧ rootWeight H old p≤(1+H)^4 := by
  have each (d) : 0≤rootFactor H old p d ∧ rootFactor H old p d≤1+H := by
    rw [rootFactor];split
    · exact ⟨zero_le_one,by linarith⟩
    · next u _ =>
        have h := AxisAssignments.AllLine.grid_kernel_bounds n hp (gridPoint (coordinates p)) (gridPoint d) (gridPoint (coordinates u))
        exact ⟨h.1,h.2.trans (by linarith)⟩
  have all (ds : List (ℤ×ℤ)) : 0≤Nibble.product (ds.map (rootFactor H old p)) ∧
      Nibble.product (ds.map (rootFactor H old p))≤(1+H)^ds.length := by
    induction ds with
    | nil => simp [Nibble.product]
    | cons d ds ih =>
      simp only [List.map_cons,List.length_cons,Nibble.product,pow_succ]
      constructor
      · exact mul_nonneg (each d).1 ih.1
      · rw [mul_comm ((1+H)^ds.length)]
        exact mul_le_mul (each d).2 ih.2 ih.1 (by linarith)
  exact all specials

/-- The same type factors as the paper, in the rational field used by
the finite retention sampler. -/
def coeff (r : ℕ) (i : Role r) : ℚ :=
  let a : Fin 2 × Dir r := finProdFinEquiv.symm i
  let h : ℚ := height (direction r a.2)
  if a.1=0 then min 1 (4/h) else min 1 (8/h^2)

theorem coeff_cast (r : ℕ) (i : Role r) : (coeff r i:ℝ)=pairedTheta r i := by
  dsimp only [coeff,pairedTheta,lineCap,axisCap]
  split <;> push_cast <;> rfl

abbrev W (H : ℚ) := (1+H)^4
abbrev D₂ (n : ℕ) (H σ : ℚ) := (1+2*σ)*n/W H

def candidates {n : ℕ} (old : Finset (Site n)) := (List.finRange (n*n)).filter (fun p=>decide (p∉old))

def eligible {n : ℕ} (old : Finset (Site n)) (H σ : ℚ) :=
  let G := G₂ n old
  clipSites G (candidates old) (rootWeight H old)
    (fun v=>(1+σ)*coeff (R n) (G.vertexType v)*n)

def coin {n : ℕ} (old : Finset (Site n)) (H : ℚ) (p : Site n) := rootWeight H old p/W H

theorem coin_valid {n : ℕ} (old : Finset (Site n)) (H : ℚ) (hp : 2<H) (p : Site n) :
    0≤coin old H p ∧ coin old H p≤1 :=
  ⟨div_nonneg (root_bound H hp old p).1 (by dsimp [W];positivity),
    (div_le_one (by dsimp [W];exact pow_pos (by linarith) _)).mpr (root_bound H hp old p).2⟩

theorem real_pass {n : ℕ} (old : Finset (Site n)) (D : ℚ) (ys : List (Site n))
    (ok : degreePass (G₂ n old) (coeff (R n)) D ys=true) : passes old (D:ℝ) ys=true := by
  classical
  apply decide_eq_true
  intro v
  have cap := retained_cap (G₂ n old) (coeff (R n)) D ys ok v
  have h := (Rat.cast_le (K:=ℝ)).mpr cap
  simpa only [Rat.cast_natCast,Rat.cast_mul,coeff_cast] using h

/-- The second step, given a codegree-admissible old history. The measure
on a failed retained graph is concentrated on the empty matching. -/
def afterOld {n : ℕ} (win : Window n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (target : List (Site n)) : ℚ :=
  let D := D₂ n H σ
  let go := degreePass (G₂ n old) (coeff (R n)) D
  let choose := fun ys h=>actualKernel win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  (randomSubset (eligible old H σ) (coin old H) (coin_valid old H hp)).expect
    (fun ys=>fibre (G₂ n old) ys target go choose)

def failMass {n : ℕ} (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H) : ℚ :=
  (randomSubset (eligible old H σ) (coin old H) (coin_valid old H hp)).expect
    (fun ys=>indicator (!(degreePass (G₂ n old) (coeff (R n)) (D₂ n H σ) ys)))

private theorem total_coin {n : ℕ} (old : Finset (Site n)) (H : ℚ) (target : List (Site n)) :
    Nibble.product (target.map (coin old H))=Nibble.product (target.map (rootWeight H old))/(W H)^target.length := by
  induction target with
  | nil => simp [Nibble.product]
  | cons p ps ih =>
    simp only [List.length_cons,List.map_cons,Nibble.product,ih]
    have mul_ratio (a b c : ℚ) (k : ℕ) : a/c*(b/c^k)=a*b/c^(k+1) := by
      rw [←mul_div_mul_comm,pow_succ,mul_comm c]
    exact mul_ratio _ _ (W H) ps.length

/-- The fixed-history estimate in Section 3. Its leading weight is the
full product over the four special directions at every root. -/
theorem second_law {n : ℕ} (win : Window n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (target : List (Site n))
    (hm : (G₂ n old).IsMatching target) (ne : target≠[])
    (present : ∀e∈target,e∈eligible old H σ) (size : target.length≤(B n)^10001) :
    let S := paperIntensity n (List.finRange (2*(inventory (R n)).length)) (pairedTheta (R n)) (D₂ n H σ)
    let ε := NibbleScale.scale (B n) (-51000)
    let mass := Nibble.product (target.map (rootWeight H old))/(W H)^target.length
    let prob := afterOld win old H σ hp code lo hi target
    (1-ε)*S^target.length*(mass-failMass old H σ hp)≤prob ∧ prob≤(1+ε)*S^target.length*mass := by
  let G := G₂ n old
  let D := D₂ n H σ
  let S := paperIntensity n (List.finRange (2*(inventory (R n)).length)) (pairedTheta (R n)) (D:ℝ)
  let ε := NibbleScale.scale (B n) (-51000)
  let go := degreePass G (coeff (R n)) D
  let law := fun ys h=>actualKernel win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  have valid := fun ys h=>actual_uniform win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  have one : (1:ℚ)<B n := by exact_mod_cast (show 1<B n by have := win.base;omega)
  have s0 : 0≤S := by
    have p0 : passes old (D:ℝ) []=true := by
      classical
      apply decide_eq_true
      intro v
      have zero : (subgraph G []).degree v=0 := by
        rw [residual_degree];simp [liveDegree,kept]
      rw [zero,Nat.cast_zero]
      have c : 0≤pairedTheta (R n) (G.vertexType v) := by
        dsimp only [pairedTheta];split <;> dsimp only [lineCap,axisCap] <;> positivity
      exact mul_nonneg c ((Real.rpow_nonneg (by positivity) _).trans lo)
    exact (actual_uniform win old (D:ℝ) code lo hi [] p0).1
  have eps : 0≤ε ∧ ε≤1 := ⟨(zpow_pos (zero_lt_one.trans one) _).le,
    (zpow_lt_one_of_neg₀ one (show (-51000:ℤ)<0 by decide)).le⟩
  have nd : (eligible old H σ).Nodup := ((List.nodup_finRange _).sublist List.filter_sublist).sublist List.filter_sublist
  have h := checked_thinning G (eligible old H σ) target nd hm ne present (coin old H) (coin_valid old H hp)
    go law S ε _ s0 eps size valid
  dsimp only at h
  rw [total_coin old H target] at h
  exact h

end
end NoFourCircle.SecondGraph
