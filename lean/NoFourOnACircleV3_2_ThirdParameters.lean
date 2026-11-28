import NoFourOnACircleV3_2_ThirdBudget
import NoFourOnACircleV3_2_RegionalSampler

namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale SecondMatching
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

abbrev G₃ (n : ℕ) (old : Bool→Finset (Site n)) := ThirdGraph.graph (R n) old
abbrev D₃ (n : ℕ) (W σ : ℚ) := (1+σ)*n/W
abbrev intensity (n : ℕ) (D : ℚ) := paperIntensity n (ThirdGraph.slots (R n)) (pairedTheta (R n)) (D:ℝ)

theorem codeScale {n} (hn : 1≤n) (old : Bool→Finset (Site n)) (ok : (G₃ n old).CodegreeCap (codeLimit n)) :
    (G₃ n old).CodegreeCap (codeCap n) := by
  intro v w ne;apply (ok v w ne).trans;apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem data {n} (w : Window n) (hn : 1≤n) (old : Bool→Finset (Site n)) (ys : List (Site n)) (D : ℚ)
    (pass : degreePass (G₃ n old) (coeff (R n)) D ys=true) (code : (G₃ n old).CodegreeCap (codeLimit n))
    (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : (D:ℝ)≤2*n) :
    let G:=subgraph (G₃ n old) ys
    G.vertexCount≤n^3 ∧ 0<(canonicalSlots G multiplicity).length ∧ Data n G multiplicity D (pairedTheta (R n)) := by
  let r:=R n;let G:=subgraph (G₃ n old) ys
  have rr:=rank r w.positiveR
  have cnt : 3*(inventory r).length≤n:=by
    rw [←rr.1];apply ((rr.2.2.trans w.rank).trans ?_)
    exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num : (1/100000:ℝ)≤1))
  have cap:=residual_codegrees (G₃ n old) (⟨[],kept ys⟩) ((List.nodup_finRange _).sublist List.filter_sublist) _ (codeScale hn old code)
  refine ⟨?_,rr.2.1,residual_fixed (G₃ n old) _ multiplicity (fixed old),rr.2.2,?_,?_,lo,hi,
    fun i=>(type_range w.positiveR i).1,fun i=>(type_range w.positiveR i).2,(budget r).2,(budget r).1⟩
  · apply (vertex_bound old).trans
    rw [show n^3=n*(n*n) by ring];exact Nat.mul_le_mul_right _ cnt
  · intro v
    have a:=(Rat.cast_le (K:=ℝ)).mpr (retained_cap _ _ _ _ pass v)
    simpa only [Rat.cast_natCast,Rat.cast_mul,coeff_cast] using a
  · intro v z ne
    have a : ((G.codegree v z):ℝ)≤(codeCap n:ℝ):=by exact_mod_cast cap v z ne
    exact a.trans (Nat.floor_le (by positivity))

def kernel {n} (w : Window n) (hn : 1≤n) (old : Bool→Finset (Site n)) (D : ℚ)
    (code : (G₃ n old).CodegreeCap (codeLimit n)) (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : (D:ℝ)≤2*n)
    (ys : List (Site n)) (pass : degreePass (G₃ n old) (coeff (R n)) D ys=true) : (subgraph (G₃ n old) ys).MatchingLaw :=
  let a:=data w hn old ys D pass code lo hi
  matchingLaw _ (CheckedRound.rounds (paper_input w a.2.2 a.2.1).1)

theorem uniform {n} (w : Window n) (hn : 1≤n) (old : Bool→Finset (Site n)) (D : ℚ)
    (code : (G₃ n old).CodegreeCap (codeLimit n)) (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : (D:ℝ)≤2*n)
    (ys : List (Site n)) (pass : degreePass (G₃ n old) (coeff (R n)) D ys=true) :
    (subgraph (G₃ n old) ys).UniformMatchingLaw (kernel w hn old D code lo hi ys pass)
      (intensity n D) (NibbleScale.scale (B n) (-51000)) ((B n)^10001) := by
  have a:=data w hn old ys D pass code lo hi
  have b:=paper_input w a.2.2 a.2.1
  exact UniformNibble.dyadic_uniform b.1 (w.vertex_bound a.1) b.2

theorem intensity_bounds {n} (w : Window n) (hn : 1≤n) (old : Bool→Finset (Site n)) (D : ℚ)
    (code : (G₃ n old).CodegreeCap (codeLimit n)) (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : (D:ℝ)≤2*n) :
    0≤ intensity n D ∧ 1-12*(n:ℝ)^(-(1/100000):ℝ)≤D*(intensity n D:ℝ) ∧
      D*(intensity n D:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ) := by
  have dp : (0:ℚ)≤D := (Rat.cast_nonneg (K:=ℝ)).mp ((Real.rpow_nonneg (by positivity) _).trans lo)
  have pass : degreePass (G₃ n old) (coeff (R n)) D []=true:=by
    apply List.all_eq_true.mpr;intro v _
    simp only [List.countP_nil,Nat.cast_zero,decide_eq_true_eq]
    apply mul_nonneg _ dp
    apply (Rat.cast_nonneg (K:=ℝ)).mp;rw [coeff_cast]
    exact (by positivity : 0≤1/(2*(R n:ℝ))^2).trans (type_range w.positiveR _).1
  have ri:=intensity_original w (data w hn old [] D pass code lo hi).2.2
  have rid : canonicalSlots (subgraph (G₃ n old) []) multiplicity=ThirdGraph.slots (R n):=rfl
  rw [rid] at ri
  exact ⟨(uniform w hn old D code lo hi [] pass).1,ri⟩

end
end NoFourCircle.ThirdGraph
