import NoFourOnACircleV3_2_CutoffLeading
import NoFourOnACircleV3_2_SquareModel
/-! # Quantitative deterministic cutoff for the complete square's axis second moment -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open FirstDirections FirstSource RootTestGeometry FixedOrder
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def cutoffPair (m : Model) (n : ℕ) (b : Direction) (k : ℕ) (e f : Chord) : Poly :=
  let u:=keepForced b
  truncPoly (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f u)) (pairSlots m e f u u) k

def nextPair (m : Model) (n : ℕ) (b : Direction) (k : ℕ) (e f : Chord) : Poly :=
  let u:=keepForced b
  orderPoly (grid n) m.heavy (times (absoluteRoot m n e u) (absoluteRoot m n f u)) (pairSlots m e f u u) k

private theorem double_abs {ι : Type*} (A : Finset ι) (F G err : ι→ι→ℝ)
    (h : ∀e∈A,∀f∈A,|F e f-G e f|≤err e f) :
    |(∑e∈A,∑f∈A,F e f)-(∑e∈A,∑f∈A,G e f)|≤∑e∈A,∑f∈A,err e f := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h e he))

/-- Both sums and the error use only the old-law leading density and
finite geometry. The expectation on the left is the full physical
square. Repeated roots and repeated compulsory partners are included. -/
theorem square_cutoff {c n} (E : Construction c n) (law : PatternLaw E) (a : Axis) (b : Direction)
    (k : ℕ) (rank : 68+3*k≤R n) :
    let X:=asExperiment E
    let m:=model E
    let A:=reflectedPairs (grid n) m.heavy a
    let L:=leading n E.α E.β E.H
    let P:=cutoffPair m n b k
    let T:=nextPair m n b k
    let M:=∑j∈X.atoms,X.law.mass j*(axisLoad m.heavy (X.first j) (X.second j) m.grid (m.raw (X.first j) (X.second j)) a/(n:ℚ))^2
    |(M:ℝ)-(∑e∈A,∑f∈A,(predicted (P e f) L:ℝ))/(n:ℝ)^2|≤
      (∑e∈A,∑f∈A,((predicted (T e f) L:ℝ)+
        envelope n E.H (68+3*k)*((cost (P e f) n:ℝ)+(cost (T e f) n:ℝ))))/(n:ℝ)^2 := by
  intro X m A L P T M
  let F (e f : Chord) := (meanPair X.atoms X.law.mass X.first X.second m a e f:ℝ)
  let G (e f : Chord) := (predicted (P e f) L:ℝ)
  let err (e f : Chord) := (predicted (T e f) L:ℝ)+envelope n E.H (68+3*k)*((cost (P e f) n:ℝ)+(cost (T e f) n:ℝ))
  have actual : (M:ℝ)=(∑e∈A,∑f∈A,F e f)/(n:ℝ)^2 := by
    have old (j : X.law.Ω) (_ : j∈X.atoms) (x : ThirdLayer.Site) (hx : x∈X.first j++X.second j) : x∈grid n := by
      have sup:=physical_history X m rfl E.support j
      exact (List.mem_append.mp hx).elim (sup.first x) (sup.second x)
    have eq:=second_moment_eq X.atoms X.law.mass X.first X.second m a n (grid n).nodup_toList (Finset.toList_toFinset _) old
    have z:=congrArg (fun x : ℚ=>(x:ℝ)) eq
    change (M:ℝ)=((_/((n:ℚ)^2):ℚ):ℝ) at z
    simpa only [F,A,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_sum] using z
  have bound (e) (he : e∈A) (f) (hf : f∈A) : |F e f-G e f|≤err e f := by
    have src:=leading_pair_truncation E law m rfl a e f he hf b b k rank
    change ((|_ - _|:ℚ):ℝ)≤_ at src
    simpa only [Rat.cast_abs,Rat.cast_sub] using src
  rw [actual]
  change |(∑e∈A,∑f∈A,F e f)/(n:ℝ)^2-(∑e∈A,∑f∈A,G e f)/(n:ℝ)^2|≤(∑e∈A,∑f∈A,err e f)/(n:ℝ)^2
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (double_abs A F G err bound) (sq_nonneg _)

end
end NoFourCircle.ThirdLayer.SquareReference
