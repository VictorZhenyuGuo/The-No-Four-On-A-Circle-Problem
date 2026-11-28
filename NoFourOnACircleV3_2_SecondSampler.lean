import NoFourOnACircleV3_2_Uniform
import NoFourOnACircleV3_2_ThinningTail
import Mathlib.Data.List.Perm.Subperm

/-! # The actual thinning and matching sampler at an old history -/
namespace NoFourCircle.SecondMatching
open NibbleProcess NibbleScale NibbleSchedule CheckedRound
set_option exponentiation.threshold 310000

def degreePass (G : FiniteTypedHypergraph) (θ : G.VertexType→ℚ) (D : ℚ) (ys : List G.Edge) :=
  degreeCheck (⟨[],ys⟩ : State G) (fun v=>θ (G.vertexType v)*D)

private theorem retained_input {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ}
    {D : ℚ} {B R C : ℕ} (inp : Input G k θ D B R C) (ys : List G.Edge) :
    Input (subgraph G ys) k θ D B R C where
  base := inp.base
  logScale := inp.logScale
  rankPos := inp.rankPos
  rankCap := inp.rankCap
  fixed := residual_fixed G _ k inp.fixed
  codegree := residual_codegrees G _ ((List.nodup_finRange _).sublist List.filter_sublist) C inp.codegree
  codeScale := inp.codeScale
  lowerD := inp.lowerD
  upperD := inp.upperD
  typeRange := inp.typeRange
  weakMass := inp.weakMass
  strongCount := inp.strongCount

theorem retained_cap (G : FiniteTypedHypergraph) (θ : G.VertexType→ℚ) (D : ℚ) (ys : List G.Edge)
    (pass : degreePass G θ D ys=true) : (subgraph G ys).DegreeCaps D θ := by
  intro v
  rw [residual_degree]
  let hit := fun e : G.Edge=>decide (v∈G.verticesOf e)
  have chk : (ys.countP hit:ℚ)≤θ (G.vertexType v)*D :=
    of_decide_eq_true (List.all_eq_true.mp pass v (List.mem_finRange v))
  apply le_trans _ chk
  change (((kept ys).countP hit:ℕ):ℚ)≤(ys.countP hit:ℚ)
  apply Rat.natCast_le_natCast.mpr
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Subperm.length_le
  apply List.Nodup.subperm
  · exact ((List.nodup_finRange _).sublist List.filter_sublist).sublist List.filter_sublist
  · intro e he
    obtain ⟨inner,outer⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp inner).2,outer⟩

/-- The true matching law on the retained graph. All retained graphs at
this history share the original slots, intensity and error. -/
def retainedLaw {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ}
    {D : ℚ} {B R C : ℕ} (inp : Input G k θ D B R C) (ys : List G.Edge)
    (_ : degreePass G θ D ys=true) : (subgraph G ys).MatchingLaw :=
  matchingLaw (subgraph G ys) (rounds (retained_input inp ys))

theorem fixed_old_history {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ}
    {D : ℚ} {B R C : ℕ} (inp : Input G k θ D B R C) (verts : G.vertexCount≤B^300003)
    (xs target : List G.Edge) (nd : xs.Nodup) (hm : G.IsMatching target) (ne : target≠[])
    (present : ∀e∈target,e∈xs) (p : G.Edge→ℚ) (valid : ∀e,0≤p e∧p e≤1)
    (size : target.length≤B^10001) :
    let S := ScheduleIntensity.common (canonicalSlots G k) θ D B
    let eps := scale B (-51000)
    let T := randomSubset xs p valid
    let P₂ := T.expect (fun ys=>fibre G ys target (degreePass G θ D) (retainedLaw inp))
    let fail := T.expect (fun ys=>indicator (!(degreePass G θ D ys)))
    let mass := Nibble.product (target.map p)
    (1-eps)*S^target.length*(mass-fail)≤P₂ ∧ P₂≤(1+eps)*S^target.length*mass := by
  let S := ScheduleIntensity.common (canonicalSlots G k) θ D B
  let ε := scale B (-51000)
  have law (ys) (pass) := UniformNibble.dyadic_uniform (retained_input inp ys) verts (retained_cap G θ D ys pass)
  have sp : 0≤S := (law [] (by
    unfold degreePass degreeCheck
    apply List.all_eq_true.mpr
    intro v _
    simp only [List.countP_nil,Nat.cast_zero,decide_eq_true_eq]
    have base : (0:ℚ)<B := by exact_mod_cast (Nat.zero_lt_of_lt inp.base)
    have th : 0≤θ (G.vertexType v) := (zpow_pos base _).le.trans (inp.typeRange _).1
    have deg : 0≤D := (zpow_pos base _).le.trans inp.lowerD
    exact mul_nonneg th deg)).1
  have big : (1:ℚ)<B := by exact_mod_cast (show 1<B by have := inp.base;omega)
  have positive : 0≤ε ∧ ε≤1 :=
    ⟨(zpow_pos (lt_trans zero_lt_one big) _).le,(zpow_lt_one_of_neg₀ big (show (-51000:ℤ)<0 by decide)).le⟩
  exact checked_thinning G xs target nd hm ne present p valid _ _ S ε _ sp positive size law

end NoFourCircle.SecondMatching
