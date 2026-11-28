import NoFourOnACircleV3_2_SecondGraph
import NoFourOnACircleV3_2_TypeBudget
import NoFourOnACircleV3_2_Matching

/-! # Original matching parameters for the populated second-layer graph -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale SecondMatching
noncomputable section

theorem slot_list (n r : ℕ) (old : Finset (Site n)) (ys : List (Site n)) :
    canonicalSlots (subgraph (secondGraph r old) ys) (fun _=>1)=List.finRange (2*(inventory r).length) := by
  simp [canonicalSlots,residual,secondGraph,graph]

theorem type_range {r : ℕ} (rp : 1≤r) (i : Role r) :
    1/(2*(r:ℝ))^2≤pairedTheta r i ∧ pairedTheta r i≤1 := by
  obtain ⟨⟨role,di⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := direction_mem r di
  have bound := (mem_box ..).mp (Finset.mem_filter.mp h).1
  have positive : 1≤height (direction r di) := by
    have f := (Finset.mem_filter.mp h).2.1
    by_contra! no
    have e1 : (direction r di).1=0 := Int.natAbs_eq_zero.mp (by unfold height at no;omega)
    have e2 : (direction r di).2=0 := Int.natAbs_eq_zero.mp (by unfold height at no;omega)
    simp [forward,e1,e2] at f
  have rh : 1≤(r:ℝ) := by exact_mod_cast rp
  have dh : (0:ℝ)<height (direction r di) := by exact_mod_cast (show 0<height (direction r di) by omega)
  have dr : (height (direction r di):ℝ)≤r := by exact_mod_cast bound
  have one : 1/(2*(r:ℝ))^2≤1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  let ht : ℝ := height (direction r di)
  have s1 : ht^2≤(r:ℝ)^2 := pow_le_pow_left₀ dh.le dr 2
  have hh : 1/(2*(r:ℝ))^2≤4/ht := (div_le_div_iff₀ (by positivity) dh).2 (by
    change ht≤(r:ℝ) at dr
    nlinarith [mul_nonneg (show 0≤(r:ℝ) by positivity) (sub_nonneg.mpr rh)])
  have ha : 1/(2*(r:ℝ))^2≤8/ht^2 := (div_le_div_iff₀ (by positivity) (sq_pos_of_pos dh)).2 (by
    nlinarith only [s1,sq_nonneg (r:ℝ)])
  fin_cases role
  · have := And.intro (le_min one hh) (min_le_left (1:ℝ) (4/ht))
    simpa only [pairedTheta,Equiv.symm_apply_apply,lineCap,if_true] using this
  · have := And.intro (le_min one ha) (min_le_left (1:ℝ) (8/ht^2))
    simpa [pairedTheta,axisCap,ht] using this

theorem second_rank (r : ℕ) (rp : 0<r) :
    0<2*(inventory r).length ∧ 2*(inventory r).length≤100*r^2 := by
  have c := Finset.card_le_card (Finset.filter_subset (fun d:ZPoint=>forward d ∧ Int.gcd d.1 d.2=1) (box r))
  change (heavy r).card≤(box r).card at c
  rw [count_box] at c
  have inc : ((1,0):ZPoint)∈heavy r := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_box ..).mpr ?_,by decide⟩
    unfold height;norm_num;omega
  have cp := Finset.card_pos.mpr ⟨_,inc⟩
  change 0<2*(heavy r).toList.length ∧ 2*(heavy r).toList.length≤_
  rw [Finset.length_toList]
  constructor <;> nlinarith [Nat.mul_le_mul_left r (show 1≤r by omega)]

abbrev G₂ (n : ℕ) (old : Finset (Site n)) := secondGraph (R n) old

def passes {n : ℕ} (old : Finset (Site n)) (D : ℝ) (ys : List (Site n)) : Bool := by
  classical
  exact decide (∀v, ((subgraph (G₂ n old) ys).degree v:ℝ) ≤ pairedTheta (R n) ((G₂ n old).vertexType v)*D)

theorem original_data {n : ℕ} (w : Window n) (old : Finset (Site n)) (ys : List (Site n)) (D : ℝ)
    (pass : passes old D ys=true) (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : D≤2*n) :
    let G := subgraph (G₂ n old) ys
    G.vertexCount≤n^3 ∧ 0<(canonicalSlots G (fun _=>1)).length ∧ Data n G (fun _=>1) D (pairedTheta (R n)) := by
  let r := R n
  let G := subgraph (G₂ n old) ys
  have ranks := second_rank r w.positiveR
  have posn : 1≤n := by
    by_contra! no
    have ee : n=0 := by omega
    subst n
    have h := w.positiveR
    norm_num [R] at h
  have nr : (1:ℝ)≤n := by exact_mod_cast posn
  have Bn : B n≤n := by
    exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  have count : 2*(inventory r).length≤n := (ranks.2.trans w.rank).trans Bn
  have fixed := residual_fixed (G₂ n old) (⟨[],kept ys⟩) (fun _=>1) (counts old (r:=r)).2.2
  have cap := residual_codegrees (G₂ n old) (⟨[],kept ys⟩) ((List.nodup_finRange _).sublist List.filter_sublist) _ code
  have deg := of_decide_eq_true (show decide (∀v, (G.degree v:ℝ)≤pairedTheta r (G.vertexType v)*D)=true from pass)
  have th := paired_budget r
  dsimp only
  refine ⟨?_,?_,fixed,?_,deg,?_,lo,hi,fun i=>(type_range w.positiveR i).1,
    fun i=>(type_range w.positiveR i).2,?_,?_⟩
  · change 2*(inventory r).length*(n*n)≤n^3
    rw [show n^3=n*(n*n) by ring];exact Nat.mul_le_mul_right _ count
  · simpa only [slot_list,List.length_finRange] using ranks.1
  · simpa only [slot_list,List.length_finRange] using ranks.2
  · intro u v ne
    have h := cap u v ne
    have hh : ((G.codegree u v):ℝ)≤(codeCap n:ℝ) := by exact_mod_cast h
    exact hh.trans (Nat.floor_le (by positivity))
  · rw [slot_list];exact th.2
  · rw [slot_list];exact th.1

/-- The returned kernel is the constructive matching on each successful
thinning, with the same rational intensity for every history and every
retained graph at fixed n and D. -/
def actualKernel {n : ℕ} (w : Window n) (old : Finset (Site n)) (D : ℝ)
    (code : (G₂ n old).CodegreeCap (codeCap n)) (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : D≤2*n)
    (ys : List (Site n)) (pass : passes old D ys=true) : (subgraph (G₂ n old) ys).MatchingLaw :=
  let facts := original_data w old ys D pass code lo hi
  matchingLaw _ (CheckedRound.rounds (paper_input w facts.2.2 facts.2.1).1)

theorem actual_uniform {n : ℕ} (w : Window n) (old : Finset (Site n)) (D : ℝ)
    (code : (G₂ n old).CodegreeCap (codeCap n)) (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : D≤2*n)
    (ys : List (Site n)) (pass : passes old D ys=true) :
    (subgraph (G₂ n old) ys).UniformMatchingLaw (actualKernel w old D code lo hi ys pass)
      (paperIntensity n (List.finRange (2*(inventory (R n)).length)) (pairedTheta (R n)) D)
      (NibbleScale.scale (B n) (-51000)) ((B n)^10001) := by
  have facts := original_data w old ys D pass code lo hi
  have inp := paper_input w facts.2.2 facts.2.1
  have h := UniformNibble.dyadic_uniform inp.1 (w.vertex_bound facts.1) inp.2
  simpa only [actualKernel,paperIntensity,slot_list] using h
end
end NoFourCircle.SecondGraph
