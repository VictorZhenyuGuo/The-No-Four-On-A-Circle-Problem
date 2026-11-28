import NoFourOnACircleV3_2_Thinning
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace NoFourCircle.SecondMatching
open FiniteTypedHypergraph NibbleProcess

theorem fibre_positive (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) : 0≤fibre G ys target pass law := by
  classical
  rw [fibre]
  split
  · next ok =>
      apply List.sum_nonneg
      intro t h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      split
      · exact (law ys ok).nonnegative a ha
      · rfl
  · split <;> norm_num

theorem fibre_incompatible (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) (nd : target.Nodup)
    (bad : ¬G.IsMatching target) : fibre G ys target pass law=0 := by
  classical
  have ne : target≠[] := by rintro rfl;exact bad ⟨List.nodup_nil,by simp⟩
  by_cases ph : pass ys=true
  · rw [fibre,dif_pos ph]
    apply List.sum_eq_zero
    intro t h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    split
    · next yes =>
        exfalso
        apply bad
        apply And.intro nd
        intro x hx y hy ne
        have inc (z) (hz : z∈target) := of_decide_eq_true (List.all_eq_true.mp yes z hz)
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (inc x hx)
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (inc y hy)
        exact ((law ys ph).matching a ha).2 _ hi _ hj (fun h=>ne (congrArg (kept ys).get h))
    · rfl
  · simp [fibre,ph,List.isEmpty_iff,ne]

theorem expect_fixed {α} (T : Draw α) (c : ℚ) : T.expect (fun _=>c)=c := by
  induction T with
  | pure x => rfl
  | flip p hp a b ia ib => simp only [Draw.expect,ia,ib];ring

theorem expect_dominated {α} (T : Draw α) (f g : α→ℚ) (h : ∀x, f x≤g x) :
    T.expect f≤T.expect g := by
  induction T with
  | pure x => exact h _
  | flip p hp a b ia ib =>
    exact add_le_add (mul_le_mul_of_nonneg_left ia hp.1) (mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr hp.2))

theorem fibre_upper (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) (ne : target≠[]) (nd : target.Nodup)
    (S eps : ℚ) (cut : ℕ) (s0 : 0≤S) (e0 : 0≤eps) (size : target.length≤cut)
    (uni : ∀ys h,(subgraph G ys).UniformMatchingLaw (law ys h) S eps cut) :
    fibre G ys target pass law≤(1+eps)*S^target.length := by
  classical
  have pos : 0≤(1+eps)*S^target.length := by positivity
  by_cases hm : G.IsMatching target
  · by_cases hit : pass ys=true ∧ ∀e∈target,e∈ys
    · rw [fibre_kept G ys target pass law hit.1 nd hit.2]
      have len := (lift_perm G ys target nd hit.2).length_eq
      simp only [List.length_map] at len
      have upper := ((uni ys hit.1).2.2 (slots G ys target) (slots_matching G ys target hm) (len ▸ size)).2
      simpa only [len] using upper
    · rw [fibre_zero G ys target pass law ne hit];exact pos
  · rw [fibre_incompatible G ys target pass law nd hm];exact pos

theorem expect_on_subsets {α : Type} [DecidableEq α] (xs : List α) (p : α→ℚ) (valid : ∀x,0≤p x ∧ p x≤1)
    (f : List α→ℚ) (zero : ∀ys, (∀e∈ys,e∈xs)→f ys=0) :
    (randomSubset xs p valid).expect f=0 := by
  induction xs generalizing f with
  | nil => exact zero [] (by simp)
  | cons a xs ih =>
    simp only [randomSubset,Draw.expect,Draw.expect_bind]
    rw [ih (fun ys=>f (a::ys)) (by
      intro ys h;apply zero;intro e he;rcases List.mem_cons.mp he with rfl|t
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h _ t))]
    rw [ih f (by intro ys h;apply zero;intro e he;exact List.mem_cons_of_mem _ (h _ he))]
    ring

theorem sampler_zero (G : FiniteTypedHypergraph) (xs target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw) (p : G.Edge→ℚ) (valid : ∀ e,0≤p e ∧ p e≤1)
    (ne : target≠[]) (nd : target.Nodup) (bad : ¬(G.IsMatching target ∧ ∀e∈target,e∈xs)) :
    (randomSubset xs p valid).expect (fun ys=>fibre G ys target pass law)=0 := by
  apply expect_on_subsets
  intro ys inside
  by_cases hm : G.IsMatching target
  · apply fibre_zero G ys target pass law ne
    rintro ⟨_,h⟩;exact bad ⟨hm,fun e he=>inside e (h e he)⟩
  · exact fibre_incompatible G ys target pass law nd hm
end NoFourCircle.SecondMatching
