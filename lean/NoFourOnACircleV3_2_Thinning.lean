import NoFourOnACircleV3_2_CheckedRound
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-! # Independent thinning followed by a checked second matching

For each fixed old history, retain the eligible edges using independent
coins. An arbitrary degree/codegree test can use the same draws. A
passing draw carries an actual law on matchings of its reindexed
residual graph; failure returns the empty set.
-/
namespace NoFourCircle.SecondMatching
open FiniteTypedHypergraph NibbleProcess

def kept {G : FiniteTypedHypergraph} (ys : List G.Edge) :=
  (List.finRange G.edgeCount).filter (fun e=>decide (e∈ys))

abbrev subgraph (G : FiniteTypedHypergraph) (ys : List G.Edge) :=
  residual G ⟨[],kept ys⟩

def slots (G : FiniteTypedHypergraph) (ys target : List G.Edge) : List (subgraph G ys).Edge :=
  (List.finRange (kept ys).length).filter (fun i=>decide ((kept ys).get i∈target))

private theorem kept_mem {G : FiniteTypedHypergraph} (ys : List G.Edge) (e : G.Edge) :
    e∈kept ys ↔ e∈ys := by simp [kept]

theorem lift_perm (G : FiniteTypedHypergraph) (ys target : List G.Edge) (nd : target.Nodup)
    (inside : ∀e∈target,e∈ys) :
    ((slots G ys target).map (kept ys).get).Perm target := by
  have ndk : (kept ys).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have nds : (slots G ys target).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (nds.map (fun _ _ => ndk.get_inj_iff.mp)) nd).mpr
  intro e
  constructor
  · rintro he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro he
    have mm := (kept_mem ys e).mpr (inside e he)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mm
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,by apply decide_eq_true; exact hi.symm ▸ he⟩,hi⟩

theorem slots_matching (G : FiniteTypedHypergraph) (ys target : List G.Edge) (hm : G.IsMatching target) :
    (subgraph G ys).IsMatching (slots G ys target) := by
  have ndk : (kept ys).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  refine ⟨(List.nodup_finRange _).sublist List.filter_sublist,?_⟩
  intro i hi j hj ne
  exact hm.2 _ (of_decide_eq_true (List.mem_filter.mp hi).2)
    _ (of_decide_eq_true (List.mem_filter.mp hj).2) (fun eq=>ne (ndk.get_inj_iff.mp eq))

private theorem inclusion_sum (G : FiniteTypedHypergraph) (L : G.MatchingLaw) (xs : List G.Edge) :
    G.inclusionProbability L xs=(L.atoms.map (fun a=>if G.includes xs a.1 then a.2 else 0)).sum := by
  unfold FiniteTypedHypergraph.inclusionProbability
  generalize L.atoms=ls
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change (if G.includes xs a.1 then a.2 else 0)+_ = _
    rw [ih]
    rfl

/-- Exact joint inclusion probability under the conditional matching law,
expressed on the original edge labels. -/
def fibre (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) : ℚ :=
  if h : pass ys then ((law ys h).atoms.map (fun a =>
    if G.includes target (a.1.map (kept ys).get) then a.2 else 0)).sum
  else if target.isEmpty then 1 else 0

theorem fibre_kept (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) (h : pass ys=true)
    (nd : target.Nodup) (inside : ∀e∈target,e∈ys) :
    fibre G ys target pass law=(subgraph G ys).inclusionProbability (law ys h) (slots G ys target) := by
  rw [fibre,dif_pos h,inclusion_sum]
  congr 1
  apply List.map_congr_left
  intro a _
  have pm := lift_perm G ys target nd inside
  have ndk : (kept ys).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have iff' : G.includes target (a.1.map (kept ys).get) = (subgraph G ys).includes (slots G ys target) a.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [FiniteTypedHypergraph.includes,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro all i hi
      have mem := all ((kept ys).get i) (pm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      exact ndk.get_inj_iff.mp eq ▸ hj
    · intro all e he
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp (pm.mem_iff.mpr he)
      exact List.mem_map.mpr ⟨i,all _ hi,eq⟩
  rw [iff']

theorem fibre_zero (G : FiniteTypedHypergraph) (ys target : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀xs,pass xs=true→(subgraph G xs).MatchingLaw) (ne : target≠[])
    (miss : ¬(pass ys=true ∧ ∀e∈target,e∈ys)) : fibre G ys target pass law=0 := by
  by_cases ph : pass ys=true
  · rw [fibre,dif_pos ph]
    have each (a : List (subgraph G ys).Edge × ℚ) : G.includes target (a.1.map (kept ys).get)=false := by
      by_contra! hh
      apply miss
      refine ⟨ph,?_⟩
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hh) e he))
      exact (kept_mem ys _).mp (List.get_mem _ i)
    simp [each]
  · simp [fibre,ph,List.isEmpty_iff,ne]

private theorem prod_map_perm {α} (f : α→ℚ) {xs ys : List α} (perm : xs.Perm ys) :
    Nibble.product (xs.map f)=Nibble.product (ys.map f) := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [Nibble.product,ih]
  | swap _ _ _ => simp [Nibble.product,mul_left_comm]
  | trans _ _ h k => exact h.trans k

private theorem mask_cylinder {α : Type} [DecidableEq α] (xs target : List α) (h : α→ℚ) :
    Nibble.cylinder (xs.map (fun a=>⟨h a, if a∈target then some true else none⟩)) =
      Nibble.product ((xs.filter (fun a=>decide (a∈target))).map h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases mem : a∈target <;> simp [Nibble.cylinder_cons,Nibble.product,mem,ih]

/-- Exact inclusion probability of any family of retained edges in the
independent thinning, including when some retain probabilities vanish. -/
theorem retain_product (G : FiniteTypedHypergraph) (xs target : List G.Edge)
    (nd : xs.Nodup) (td : target.Nodup) (inside : ∀ e∈target,e∈xs)
    (p : G.Edge→ℚ) (valid : ∀ e,0≤p e ∧ p e≤1) :
    (randomSubset xs p valid).expect (fun ys=>indicator (G.includes target ys)) =
      Nibble.product (target.map p) := by
  let req := fun a : G.Edge => if a∈target then some true else none
  have eq (ys : List G.Edge) : satisfies xs req (fun a=>decide (a∈ys))=G.includes target ys := by
    apply Bool.eq_iff_iff.mpr
    simp only [satisfies,FiniteTypedHypergraph.includes,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro all a ha
      simpa [req,ha,Nibble.allows] using all a (inside a ha)
    · intro all a _
      by_cases ha : a∈target
      · simp [req,ha,Nibble.allows,all a ha]
      · simp [req,ha,Nibble.allows]
  have h := randomSubset_cylinder xs nd p valid req
  simp only [eq] at h
  rw [h,mask_cylinder]
  apply prod_map_perm
  apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) td).mpr
  intro a
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  exact inside a

private theorem expect_mono {α} (T : Draw α) (f g : α→ℚ) (h : ∀x, f x≤g x) :
    T.expect f≤T.expect g := by
  induction T with
  | pure x => exact h _
  | flip p hp a b ia ib =>
    exact add_le_add (mul_le_mul_of_nonneg_left ia hp.1) (mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr hp.2))

private theorem expect_sub {α} (T : Draw α) (f g : α→ℚ) :
    T.expect (fun a=>f a-g a)=T.expect f-T.expect g := by
  induction T with
  | pure x => rfl
  | flip p hp a b ia ib => simp [Draw.expect,ia,ib];ring

private theorem expect_scale {α} (T : Draw α) (c : ℚ) (f : α→ℚ) :
    T.expect (fun a=>c*f a)=c*T.expect f := by
  induction T with
  | pure x => rfl
  | flip p hp a b ia ib => simp [Draw.expect,ia,ib];ring

/-- Conditional joint-inclusion estimate after thinning. The additive
loss uses only the probability that the actual test fails. In particular
the test may be correlated with retention of all targets. -/
theorem checked_thinning (G : FiniteTypedHypergraph) (xs target : List G.Edge)
    (nd : xs.Nodup) (hm : G.IsMatching target) (ne : target≠[]) (inside : ∀ e∈target,e∈xs)
    (p : G.Edge→ℚ) (valid : ∀ e,0≤p e ∧ p e≤1)
    (pass : List G.Edge→Bool) (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw)
    (S eps : ℚ) (cut : ℕ) (si : 0≤S) (ep : 0≤eps ∧ eps≤1) (sz : target.length≤cut)
    (uni : ∀ ys h,(subgraph G ys).UniformMatchingLaw (law ys h) S eps cut) :
    let tree := randomSubset xs p valid
    let prob := tree.expect (fun ys=>fibre G ys target pass law)
    let failure := tree.expect (fun ys=>indicator (!(pass ys)))
    let mass := Nibble.product (target.map p)
    let b := S^target.length
    (1-eps)*b*(mass-failure)≤prob ∧ prob≤(1+eps)*b*mass := by
  let l := (1-eps)*S^target.length
  let u := (1+eps)*S^target.length
  have lp : 0≤l := mul_nonneg (sub_nonneg.mpr ep.2) (pow_nonneg si _)
  have up : 0≤u := mul_nonneg (by linarith [ep.1]) (pow_nonneg si _)
  let tree := randomSubset xs p valid
  let keptAll := fun ys=>indicator (G.includes target ys)
  let failure := fun ys=>indicator (!(pass ys))
  let val := fun ys=>fibre G ys target pass law
  have pt (ys : List G.Edge) : l*(keptAll ys-failure ys)≤val ys ∧ val ys≤u*keptAll ys := by
    by_cases a : pass ys=true ∧ ∀e∈target,e∈ys
    · have keep := (lift_perm G ys target hm.1 a.2).length_eq
      simp only [List.length_map] at keep
      have h := (uni ys a.1).2.2 (slots G ys target) (slots_matching G ys target hm) (keep ▸ sz)
      rw [keep] at h
      have ev : G.includes target ys=true := by simpa [FiniteTypedHypergraph.includes,List.all_eq_true] using a.2
      simpa [l,u,keptAll,failure,val,a.1,ev,indicator,fibre_kept G ys target pass law a.1 hm.1 a.2] using h
    · rw [show val ys=0 from fibre_zero G ys target pass law ne a]
      cases ph : pass ys <;> cases he : G.includes target ys
      all_goals try simp [keptAll,failure,ph,he,indicator,lp,up]
      exact False.elim (a ⟨ph,by simpa [FiniteTypedHypergraph.includes,List.all_eq_true] using he⟩)
  have L := expect_mono tree _ _ (fun y=>(pt y).1)
  have U := expect_mono tree _ _ (fun y=>(pt y).2)
  change tree.expect (fun y=>l*(keptAll y-failure y))≤tree.expect val at L
  change tree.expect val≤tree.expect (fun y=>u*keptAll y) at U
  rw [expect_scale,expect_sub] at L
  rw [expect_scale] at U
  have exactMass : tree.expect keptAll=Nibble.product (target.map p) := retain_product G xs target nd hm.1 inside p valid
  rw [exactMass] at L U
  exact ⟨L,U⟩

end NoFourCircle.SecondMatching
