import NoFourOnACircleV3_2_Directions
import NoFourOnACircleV3_2_Matching
namespace NoFourCircle.FirstDirections
open FirstLineGraph NibbleSchedule PaperScale SourceMatching
open scoped BigOperators
noncomputable section

def inventory (r : ℕ) := (heavy r).toList
def direction (r : ℕ) := (inventory r).get
def firstGraph (n r : ℕ) := graph (fun i (p : Site n)=>lineLabel (direction r i) p)
def theta (r : ℕ) (i : Fin (inventory r).length) := lineCap (direction r i)

theorem direction_mem (r : ℕ) (i : Fin (inventory r).length) : direction r i∈heavy r :=
  Finset.mem_toList.mp (List.get_mem _ _)

theorem different (r : ℕ) (i j : Fin (inventory r).length) (ne : i≠j) :
    (direction r i).1*(direction r j).2≠(direction r i).2*(direction r j).1 :=
  nonparallel (direction_mem r i) (direction_mem r j)
    (fun h=>ne ((Finset.nodup_toList (heavy r)).get_inj_iff.mp h))

private theorem slots (n r : ℕ) : canonicalSlots (firstGraph n r) (fun _=>1)=List.finRange (inventory r).length := by
  simp [canonicalSlots,firstGraph,graph]

private theorem strong_indices (r : ℕ) :
    ((List.finRange (inventory r).length).filter (fun i=> !decide (2*theta r i≤1))).length≤336 := by
  let pred := fun d : ZPoint=> !decide (2*lineCap d≤1)
  have id : ((inventory r).filter pred).length=
      ((List.finRange (inventory r).length).filter (fun i=> !decide (2*theta r i≤1))).length := by
    conv_lhs => rw [←List.map_get_finRange (inventory r),List.filter_map,List.length_map]
    rfl
  rw [←id]
  unfold inventory
  rw [←List.toFinset_card_of_nodup ((Finset.nodup_toList (heavy r)).filter pred)]
  apply le_trans _ (count_strong r); apply Finset.card_le_card
  intro d h; simpa [inventory,pred] using h

private theorem weak_indices (r : ℕ) :
    (((List.finRange (inventory r).length).filter (fun i=>decide (2*theta r i≤1))).map (theta r)).sum≤80*r := by
  let xs := List.finRange (inventory r).length
  have sub (l : List (Fin (inventory r).length)) :
      ((l.filter (fun i=>decide (2*theta r i≤1))).map (theta r)).sum≤(l.map (theta r)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a : 0≤theta r i := by dsimp [theta,lineCap]; positivity
      by_cases h : 2*theta r i≤1 <;> simp [h] <;> linarith
  apply (sub xs).trans
  have eqn : (xs.map (theta r)).sum=∑d∈heavy r,lineCap d := by
    rw [←Finset.toList_toFinset (heavy r),List.sum_toFinset _ (Finset.nodup_toList _)]
    change (xs.map (lineCap ∘ (inventory r).get)).sum=_
    rw [←List.map_map,List.map_get_finRange]
    rfl
  rw [eqn]
  linarith [mass_all r,show (0:ℝ)≤r by positivity]

theorem paper_data {n : ℕ} (w : Window n) (large : 2≤n) :
    let G := firstGraph n (R n)
    G.vertexCount≤n^3 ∧ Data n G (fun _=>1) (n:ℝ) (theta (R n)) := by
  let r := R n
  let G := firstGraph n r
  have nr : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have Bn : B n≤n := by
    exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  have rn : r≤n := by
    have h := w.rank
    change 100*r^2≤B n at h
    have rp := w.positiveR
    change 0<r at rp
    nlinarith
  have inv : (inventory r).length=(heavy r).card := Finset.length_toList _
  have rank := heavy_rank r w.positiveR
  have heights (i) : 1≤height (direction r i) ∧ height (direction r i)≤r := by
    have h := direction_mem r i
    have P := (Finset.mem_filter.mp h).2.1
    refine ⟨?_,(mem_box ..).mp (Finset.mem_filter.mp h).1⟩
    by_contra! bad
    have a : (direction r i).1=0 := Int.natAbs_eq_zero.mp (by unfold height at bad; omega)
    have b : (direction r i).2=0 := Int.natAbs_eq_zero.mp (by unfold height at bad; omega)
    simp [forward,a,b] at P
  have casegraph := grid_graph (n:=n) (direction r) (different r)
  have rg := Nat.le_trans rank w.rank
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (inventory r).length*(n*n)≤n^3
    rw [inv,show n^3=n*(n*n) by ring]; exact Nat.mul_le_mul_right _ (rg.trans Bn)
  · exact casegraph.1
  · rw [slots, List.length_finRange,inv]; exact rank
  · intro v
    exact grid_degree_cap (direction r) (fun i=>(Finset.mem_filter.mp (direction_mem r i)).2.2)
      (fun i=> ⟨(heights i).1,(heights i).2.trans rn⟩) v
  · intro x y ne
    have h := casegraph.2 x y ne
    exact (show ((G.codegree x y):ℝ)≤1 by exact_mod_cast h).trans (Real.one_le_rpow nr (by norm_num))
  · exact Real.rpow_le_self_of_one_le nr (by norm_num)
  · linarith
  · intro i
    have hm : (0:ℝ)<height (direction r i) := by exact_mod_cast (heights i).1
    have hr : (1:ℝ)≤r := by exact_mod_cast w.positiveR
    have upper : (height (direction r i):ℝ)≤r := by exact_mod_cast (heights i).2
    change 1/(2*(r:ℝ))^2≤min 1 (4/(height (direction r i):ℝ))
    apply le_min
    · apply (div_le_iff₀ (by positivity)).2; nlinarith
    · apply (div_le_div_iff₀ (by positivity) hm).2; nlinarith
  · intro i; exact min_le_left _ _
  · rw [slots]; exact weak_indices r
  · rw [slots]; exact strong_indices r

/-- The first matching in Section 3 on the actual square, with every
primitive heavy direction present, has the joint inclusion estimate
from Section 2 at the paper's intensity. -/
theorem first_matching : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ law : (firstGraph n (R n)).MatchingLaw,
      PaperMatching.PaperLaw n (firstGraph n (R n)) (fun _=>1) (n:ℝ) (theta (R n)) law := by
  filter_upwards [eventually_window,Filter.eventually_ge_atTop 2,PaperMatching.matching_lemma] with n w l m
  have h := paper_data w l
  exact m _ _ _ _ h.1 h.2
end
end NoFourCircle.FirstDirections
