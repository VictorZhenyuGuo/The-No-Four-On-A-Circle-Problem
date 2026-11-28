import NoFourOnACircleV3_2_Pattern
import NoFourOnACircleV3_2_TwoAxisRoots

/-! # Local witnesses for exceptional probe configurations at arbitrary order

Clipping to the union of local obstruction events lets all other actual
axis occupancy indicators be bounded by one.  No decomposition of a
large collection of repeated endpoints into connected components is
required. -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoAxisRoots AxisVacancy JointPattern JointPattern.History
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def ends (g : Chord) : Finset Site := {g.1,g.2}
def meets (T : Finset Site) (g : Chord) : Prop := g.1∈T ∨ g.2∈T
def nearPins (D : Finset Direction) (T : Finset Site) (g : Chord) : Prop := ∃x∈T,Exceptional D (x,x) g

private theorem endCount {n heavy a g} (hg : g∈reflectedPairs (grid n) heavy a) : (ends g).card=2 := by
  have ne:=((mem_pairs _ _ _ _).mp hg).2.2.1
  simp [ends,ne]

private theorem repeat_count {n heavy a} (T : Finset Site) :
    ((reflectedPairs (grid n) heavy a).filter (meets T)).card≤2*T.card := by
  let A:=reflectedPairs (grid n) heavy a
  let left:=A.filter (fun g=>g.1∈T)
  let right:=A.filter (fun g=>g.2∈T)
  have l : left.card≤T.card:=Finset.card_le_card_of_injOn Prod.fst (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ hx _ hy=>endpoint_injective false (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
  have r : right.card≤T.card:=Finset.card_le_card_of_injOn Prod.snd (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ hx _ hy=>endpoint_injective true (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
  have sub : A.filter (meets T)⊆left∪right:= by
    intro g hg
    obtain ⟨ha,h|h⟩:=Finset.mem_filter.mp hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,h⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem near_count (n) (heavy : Site→Site→Bool) (a : Axis) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (T : Finset Site) :
    ((reflectedPairs (grid n) heavy a).filter (nearPins D T)).card≤T.card*(4*(1+D.card*n)) := by
  let A:=reflectedPairs (grid n) heavy a
  let F:=fun u : Site=>A.filter (Exceptional D (u,u))
  have sub : A.filter (nearPins D T) ⊆ T.biUnion F := by
    intro g hg
    obtain ⟨h,x,hx,ex⟩:=Finset.mem_filter.mp hg
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨h,ex⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (s:=T) (fun x _=>exceptional_per_root n D nz heavy a (x,x))).trans_eq (by simp)))

private theorem adjacent {D : Finset Direction} {T : Finset Site} {e : Chord} (h : meets T e) : nearPins D T e := by
  rcases h with a|b
  · exact ⟨e.1,a,false,false,Or.inl rfl⟩
  · exact ⟨e.2,b,true,true,Or.inl rfl⟩

private theorem any_exceptional {D : Finset Direction} {e f : Chord} (h : Exceptional D e f) : nearPins D (ends e) f := by
  obtain ⟨b,j,h⟩:=h
  refine ⟨endpoint b e,?_,b,j,?_⟩
  · cases b <;> simp [ends,endpoint]
  · cases b <;> exact h

private theorem fresh_one {T : Finset Site} {e : Chord} (free : ¬ends e⊆T) : 1≤((ends e)\T).card := by
  apply Finset.card_pos.mpr
  obtain ⟨x,xe,xt⟩:=Finset.not_subset.mp free
  exact ⟨x,Finset.mem_sdiff.mpr ⟨xe,xt⟩⟩

private theorem fresh_two {n heavy a} {T : Finset Site} {e : Chord} (hg : e∈reflectedPairs (grid n) heavy a)
    (none : ¬meets T e) : ((ends e)\T).card=2 := by
  have dis : Disjoint (ends e) T := by
    apply Finset.disjoint_left.mpr
    intro p hp seen
    rcases Finset.mem_insert.mp hp with rfl|hx
    · exact none (Or.inl seen)
    · exact none (Or.inr (Finset.mem_singleton.mp hx ▸seen))
  rw [Finset.sdiff_eq_self_of_disjoint dis,endCount hg]

/-- Sum of exceptional *single* probes near any fixed set of anchors.
An endpoint actually repeated at an anchor costs one new site. Every
other probe costs two. Equality with an entirely fixed chord is excluded
explicitly by the regularity of the previously chosen line marks. -/
theorem one_probe (n) (heavy : Site→Site→Bool) (a : Axis) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (T : Finset Site)
    (v : Chord→ℚ) (C b : ℚ) (cp : 0≤C) (bp : 0≤b ∧ b≤1)
    (bound : ∀g∈reflectedPairs (grid n) heavy a,nearPins D T g →
      v g≤C*b^(((ends g)\T).card))
    (noFixed : ∀g∈reflectedPairs (grid n) heavy a,¬ends g⊆T) :
    (∑g∈(reflectedPairs (grid n) heavy a).filter (nearPins D T),v g) ≤
      C*((2*T.card:ℕ)*b + (T.card*(4*(1+D.card*n)):ℕ)*b^2) := by
  let A:=reflectedPairs (grid n) heavy a
  let F:=A.filter (nearPins D T)
  have pointwise (g) (hg : g∈F) : v g≤(if meets T g then C*b else 0)+C*b^2 := by
    obtain ⟨ga,near⟩:=Finset.mem_filter.mp hg
    have h:=bound g ga near
    by_cases m : meets T g
    · rw [if_pos m]
      have t:=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one bp.1 bp.2 (fresh_one (noFixed g ga))) cp
      rw [pow_one] at t
      exact (h.trans t).trans (le_add_of_nonneg_right (mul_nonneg cp (sq_nonneg b)))
    · rw [if_neg m,zero_add,fresh_two ga m] at *;exact h
  have z:=Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at z
  have sub : F.filter (meets T)⊆A.filter (meets T) := fun _ hg=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,(Finset.mem_filter.mp hg).2⟩
  have c1 : ((F.filter (meets T)).card:ℚ)≤(2*T.card:ℕ) := by exact_mod_cast (Finset.card_le_card sub).trans (repeat_count T)
  have c2 : (F.card:ℚ)≤(T.card*(4*(1+D.card*n)):ℕ):=by exact_mod_cast near_count n heavy a D nz T
  exact z.trans ((add_le_add (mul_le_mul_of_nonneg_right c1 (mul_nonneg cp bp.1)) (mul_le_mul_of_nonneg_right c2 (mul_nonneg cp (sq_nonneg b)))).trans_eq (by ring))

private theorem distinct_no_fixed {n heavy a b e} (ab : a≠b) (he : e∈reflectedPairs (grid n) heavy a) :
    ∀g∈reflectedPairs (grid n) heavy b,¬ends g⊆ends e := by
  intro g hg sub
  have old:=((mem_pairs ..).mp he).2.2.2.2
  obtain ⟨_,_,diff,_,new⟩:=(mem_pairs ..).mp hg
  have different : ProbeGraph.axisOf e.1 e.2≠ProbeGraph.axisOf g.1 g.2 :=fun eq=>ab (old.symm.trans (eq.trans new))
  obtain part|part:=ProbeGraph.distinct_queries_new_site diff different
  · exact (by simpa [ends,part.1,part.2] using sub (show g.1∈ends g by simp [ends]) : False)
  · exact (by simpa [ends,part.1,part.2] using sub (show g.2∈ends g by simp [ends]) : False)

/-- The two-probe exceptional incidence mass for any two *different*
prescribed axes. Shared endpoints cost three new sites overall. Disjoint
unintended heavy joins cost four but eliminate one free coordinate. -/
theorem two_probes (n) (heavy : Site→Site→Bool) (a b : Axis) (different : a≠b)
    (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (v : Chord→Chord→ℚ) (C q : ℚ) (cp : 0≤C) (bp : 0≤q ∧ q≤1)
    (bound : ∀e∈reflectedPairs (grid n) heavy a,∀g∈reflectedPairs (grid n) heavy b,nearPins D (ends e) g →
      v e g≤C*q^(ends e∪ends g).card) :
    (∑e∈reflectedPairs (grid n) heavy a,
      ∑g∈(reflectedPairs (grid n) heavy b).filter (nearPins D (ends e)),v e g) ≤
      (n:ℚ)^2*C*q^2*(4*q + (8*(1+D.card*n):ℕ)*q^2) := by
  have per (e : Chord) (he : e∈reflectedPairs (grid n) heavy a) :
      (∑g∈(reflectedPairs (grid n) heavy b).filter (nearPins D (ends e)),v e g)≤
      (C*q^2)*(4*q + (8*(1+D.card*n):ℕ)*q^2) := by
    have t:=one_probe n heavy b D nz (ends e) (v e) (C*q^2) q (mul_nonneg cp (sq_nonneg q)) bp
      (fun g hg hx=> (bound _ he _ hg hx).trans_eq (by
        rw [Finset.union_comm,←Finset.card_sdiff_add_card,endCount he,pow_add];ring)) (distinct_no_fixed different he)
    simpa only [endCount he,Nat.reduceMul,Nat.cast_ofNat,show (2*(4*(1+D.card*n)))=8*(1+D.card*n) by omega] using t
  have sz : ((reflectedPairs (grid n) heavy a).card:ℚ)≤(n:ℚ)^2:=by exact_mod_cast (pair_count (grid n) heavy a).trans (grid_card n)
  have z:=Finset.sum_le_sum per
  rw [Finset.sum_const,nsmul_eq_mul] at z
  exact z.trans ((mul_le_mul_of_nonneg_right sz (by positivity [bp.1])).trans_eq (by ring))

private theorem local_event_bound {ι Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (pos : ∀s∈out,0≤w s) (T : Finset Site) (J : Finset ι) (add : ι→Finset Site) :
    badMass out w M T (fun o=>∃j∈J,add j⊆M o) ≤ ∑j∈J,marginal out w M (T∪add j) := by
  have u:=union_bound out w M T pos J (fun j o=>add j⊆M o)
  apply u.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  unfold badMass marginal
  apply Finset.sum_congr rfl
  intro o _
  by_cases t : T⊆M o <;> by_cases h : add j⊆M o <;> simp [t,h,event,Finset.union_subset_iff]

/-- Arbitrary previously specified sites and one query axis. On the
regular line stage an entirely prescribed chord never has this query
axis.  One can impose any additional zero-one history constraints on the
event on the left by monotonicity. -/
theorem pinned_one {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site) (wp : ∀o∈out,0≤w o)
    (n) (heavy : Site→Site→Bool) (a : Axis) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (T : Finset Site)
    (C q : ℚ) (cp : 0≤C) (bp : 0≤q ∧ q≤1)
    (spread : ∀X : Finset Site,X.card≤T.card+4 → marginal out w M X≤C*q^X.card)
    (noFixed : ∀g∈reflectedPairs (grid n) heavy a,¬ends g⊆T) :
    badMass out w M T (fun o=>∃g∈(reflectedPairs (grid n) heavy a).filter (nearPins D T),ends g⊆M o)≤
      C*q^T.card*((2*T.card:ℕ)*q+(T.card*(4*(1+D.card*n)):ℕ)*q^2) := by
  refine (local_event_bound out w M wp T _ ends).trans (one_probe n heavy a D nz T _ (C*q^T.card) q (by positivity [bp.1]) bp ?_ noFixed)
  intro g hg _
  have card : (T∪ends g).card≤T.card+4 := (Finset.card_union_le T (ends g)).trans (by rw [endCount hg];omega)
  exact (spread _ card).trans_eq (by rw [Finset.union_comm,←Finset.card_sdiff_add_card,pow_add];ring)

/-- The joint event of a close pair of probes after both avoid the
previously specified sites. In particular the bound is relative to
the original scale q^|T|, including in the repeated-endpoint case. -/
theorem pinned_two {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site) (wp : ∀o∈out,0≤w o)
    (n) (heavy : Site→Site→Bool) (a b : Axis) (different : a≠b) (D : Finset Direction)
    (nz : ∀d∈D,d≠(0,0)) (T : Finset Site) (C q : ℚ) (cp : 0≤C) (bp : 0≤q ∧ q≤1)
    (spread : ∀X : Finset Site,X.card≤T.card+4 → marginal out w M X≤C*q^X.card) :
    let A:=reflectedPairs (grid n) heavy a
    let B:=fun e=>(reflectedPairs (grid n) heavy b).filter (nearPins D (ends e))
    badMass out w M T (fun o=>∃e∈A,∃g∈B e,Disjoint T (ends e∪ends g) ∧ (ends e∪ends g)⊆M o) ≤
      (n:ℚ)^2*(C*q^T.card)*q^2*(4*q+(8*(1+D.card*n):ℕ)*q^2) := by
  classical
  intro A B
  let v:=fun e g : Chord=>if Disjoint T (ends e∪ends g) then marginal out w M (T∪(ends e∪ends g)) else 0
  have nested (e : Chord) : badMass out w M T (fun o=>∃g∈B e,Disjoint T (ends e∪ends g) ∧ (ends e∪ends g)⊆M o) ≤∑g∈B e,v e g := by
    apply (union_bound out w M T wp (B e) _).trans
    apply Finset.sum_le_sum
    intro g _
    by_cases d : Disjoint T (ends e∪ends g)
    · apply le_of_eq
      unfold badMass v marginal;rw [if_pos d];apply Finset.sum_congr rfl
      intro o _
      by_cases h : T⊆M o <;> by_cases k : ends e∪ends g⊆M o <;> simp [d,h,k,event,Finset.union_subset_iff]
    · rw [show v e g=0 by exact if_neg d]
      simp only [badMass,d,false_and,if_false,Finset.sum_const_zero,le_refl]
  apply ((union_bound out w M T wp A _).trans (Finset.sum_le_sum (fun e _=>nested e))).trans
  apply two_probes n heavy a b different D nz v (C*q^T.card) q (by positivity [bp.1]) bp
  intro e he g hg _
  unfold v
  split
  · next d =>
      have sz : (ends e∪ends g).card≤4 := (Finset.card_union_le ..).trans (by rw [endCount he,endCount hg])
      rw [mul_assoc,←pow_add,←Finset.card_union_of_disjoint d];exact spread _ (by rw [Finset.card_union_of_disjoint d];omega)
  · positivity [bp.1]


/-- The complete set of probe-stage exceptions once the line marks are
fixed. If any probe approaches a previous mark, use the one-probe event
first. The remaining two-probe events use four sites disjoint from the
previous marks, with up to one repeated endpoint between the probes. -/
def defect (n : ℕ) (heavy : Site→Site→Bool) (D : Finset Direction) (queries : Finset Axis)
    (T M : Finset Site) : Prop :=
  (∃a∈queries,∃e∈(reflectedPairs (grid n) heavy a).filter (nearPins D T),ends e⊆M) ∨
  (∃ab∈queries.offDiag,∃e∈reflectedPairs (grid n) heavy ab.1,
    ∃g∈(reflectedPairs (grid n) heavy ab.2).filter (nearPins D (ends e)),Disjoint T (ends e∪ends g) ∧ ends e∪ends g⊆M)

theorem all_probes {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site) (wp : ∀o∈out,0≤w o)
    (n : ℕ) (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (queries : Finset Axis) (T : Finset Site) (C q : ℚ) (cp : 0≤C) (bp : 0≤q ∧ q≤1)
    (spread : ∀X : Finset Site,X.card≤T.card+4 → marginal out w M X≤C*q^X.card)
    (clean : ∀a∈queries,∀g∈reflectedPairs (grid n) heavy a,¬ends g⊆T) :
    badMass out w M T (fun o=>defect n heavy D queries T (M o)) ≤
      queries.card*(C*q^T.card*((2*T.card:ℕ)*q+(T.card*(4*(1+D.card*n)):ℕ)*q^2))+
      queries.offDiag.card*((n:ℚ)^2*(C*q^T.card)*q^2*(4*q+(8*(1+D.card*n):ℕ)*q^2)) := by
  let one := fun (a : Axis) (o : Ω)=>∃g∈(reflectedPairs (grid n) heavy a).filter (nearPins D T),ends g⊆M o
  let two := fun (ab : Axis×Axis) (o : Ω)=>∃e∈reflectedPairs (grid n) heavy ab.1,
    ∃g∈(reflectedPairs (grid n) heavy ab.2).filter (nearPins D (ends e)),Disjoint T (ends e∪ends g) ∧ ends e∪ends g⊆M o
  have s1 := (union_bound out w M T wp queries one).trans (Finset.sum_le_sum (s:=queries)
    (fun a ha=>pinned_one out w M wp n heavy a D nz T C q cp bp spread (clean _ ha)))
  have s2 := (union_bound out w M T wp queries.offDiag two).trans (Finset.sum_le_sum (s:=queries.offDiag)
    (fun ab hab=>pinned_two out w M wp n heavy ab.1 ab.2 (Finset.mem_offDiag.mp hab).2.2 D nz T C q cp bp spread))
  simp only [Finset.sum_const,nsmul_eq_mul] at s1 s2
  apply le_trans _ (add_le_add s1 s2)
  unfold badMass defect
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o ho
  have p : 0≤w o*event (M o) T := mul_nonneg (wp o ho) (by unfold event;split <;> norm_num)
  change (@ite ℚ ((∃a∈queries,one a o) ∨ (∃a∈queries.offDiag,two a o)) (Classical.propDecidable _) (w o*event (M o) T) 0)≤_
  by_cases s : ∃a∈queries,one a o
  · rw [if_pos (Or.inl s),if_pos s]
    exact le_add_of_nonneg_right (by split <;> first | exact p | rfl)
  · rw [if_neg s,zero_add]
    by_cases t : ∃a∈queries.offDiag,two a o
    · rw [if_pos (Or.inr t),if_pos t]
    · rw [if_neg (not_or.mpr ⟨s,t⟩),if_neg t]

/-- At density B/n the preceding bound costs only one additional power
of n^{-1}, with polynomial dependence on the number of directions,
queries, prescribed marks and the coarse spreading constant. -/
theorem paper_probe_loss {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site) (wp : ∀o∈out,0≤w o)
    (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (A : Finset Axis) (T : Finset Site) (C B : ℚ) (cp : 0≤C) (b1 : 1≤B) (bn : B≤n)
    (spread : ∀X : Finset Site,X.card≤T.card+4 → marginal out w M X≤C*(B/n)^X.card)
    (clean : ∀a∈A,∀g∈reflectedPairs (grid n) heavy a,¬ends g⊆T) :
    badMass out w M T (fun o=>defect n heavy D A T (M o)) ≤
      (C*(B/n)^T.card)/n * (A.card*(T.card*(2*B+4*(1+D.card:ℚ)*B^2)) +
        A.offDiag.card*(4*B^3+8*(1+D.card:ℚ)*B^4)) := by
  have pos : (0:ℚ)<n:=by exact_mod_cast np
  have n1 : (1:ℚ)≤n:=by exact_mod_cast np
  have bp : 0≤B/n ∧ B/n≤1:=⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr bn⟩
  apply (all_probes out w M wp n heavy D nz A T C (B/n) cp bp spread clean).trans
  push_cast
  have m : 1+(D.card:ℚ)*n≤(1+D.card:ℚ)*n:=by linarith
  let q:=B/(n:ℚ)
  let z:=C*q^T.card
  have zpos : 0≤z:=mul_nonneg cp (pow_nonneg bp.1 _)
  change (A.card:ℚ)*(z*(2*T.card*q+T.card*(4*(1+D.card*n))*q^2))+
    A.offDiag.card*((n:ℚ)^2*z*q^2*(4*q+8*(1+D.card*n)*q^2)) ≤_
  calc
    _ ≤ (A.card:ℚ)*(z*(2*T.card*q+T.card*(4*((1+D.card:ℚ)*n))*q^2))+
      A.offDiag.card*((n:ℚ)^2*z*q^2*(4*q+8*((1+D.card:ℚ)*n)*q^2)) := by gcongr
    _ = _ := by dsimp [z,q];field_simp


/-- A subset of the terms in the ordinary probe expansion. Each of these
axes is required to be occupied. -/
def occupiedAll (n : ℕ) (heavy : Site→Site→Bool) (A : Finset Axis) (use : Chord→Prop) : Prop :=
  ∀a∈A,∃g∈reflectedPairs (grid n) heavy a,use g

def regularChoices (n : ℕ) (heavy : Site→Site→Bool) (A : Finset Axis) (D : Finset Direction) (T : Finset Site)
    (use : Chord→Prop) : Prop :=
  ∃f : {a // a∈A}→Chord, (∀a,f a∈reflectedPairs (grid n) heavy a.val ∧ use (f a)) ∧
    (∀a,¬nearPins D T (f a)) ∧ (∀a b,a≠b→¬nearPins D (ends (f a)) (f b))

private theorem gates_regular {n heavy A D T use} (r : regularChoices n heavy A D T use) : occupiedAll n heavy A use :=
  fun a ha => ⟨r.choose ⟨a,ha⟩,r.choose_spec.1 ⟨a,ha⟩⟩

/-- A first exceptional pair or endpoint already witnesses the loss of
the entire positive probe product, irrespective of how many other axes
are occupied.  This covers cycles of arbitrarily many reflections. -/
theorem irregular_witness {n heavy A D T M use} (members : ∀g,use g→ends g⊆M)
    (all : occupiedAll n heavy A use) (no : ¬regularChoices n heavy A D T use) :
    defect n heavy D A T M := by
  classical
  choose f hf using (fun a : {a // a∈A}=>all _ a.prop)
  by_cases touch : ∃a,nearPins D T (f a)
  · obtain ⟨a,ha⟩:=touch
    exact Or.inl ⟨a.val,a.prop,f a,Finset.mem_filter.mpr ⟨(hf a).1,ha⟩,members _ (hf a).2⟩
  · push_neg at touch
    by_contra nothing
    apply no
    refine ⟨f,hf,touch,?_⟩
    intro a b ab near
    have dis (a : {a // a∈A}) : Disjoint T (ends (f a)) := by
      apply Finset.disjoint_left.mpr
      intro x xi xend
      apply touch a
      rcases Finset.mem_insert.mp xend with rfl|eq
      · exact adjacent (Or.inl xi)
      · exact adjacent (Or.inr (Finset.mem_singleton.mp eq ▸xi))
    exact nothing (Or.inr ⟨(a.val,b.val),Finset.mem_offDiag.mpr ⟨a.prop,b.prop,fun eq=>ab (Subtype.ext eq)⟩,
      f a,(hf a).1,f b,Finset.mem_filter.mpr ⟨(hf b).1,near⟩,Finset.disjoint_union_right.mpr ⟨dis a,dis b⟩,
      Finset.union_subset (members _ (hf a).2) (members _ (hf b).2)⟩)

/-- Signed weight comparison for the complete fixed family, not just a
count of exceptional configurations.  Remaining retained tests, fixed
coefficients and extra gates may all be included in Y. -/
theorem weighted_regularization {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site) (wp : ∀o∈out,0≤w o)
    (n : ℕ) (heavy : Site→Site→Bool) (A : Finset Axis) (D : Finset Direction) (T : Finset Site)
    (use : Ω→Chord→Prop) (admitted : ∀o∈out,∀g,use o g→ends g⊆M o)
    (Y : Ω→ℚ) (K : ℚ) (bounded : ∀o∈out,|Y o|≤K) :
    |(∑o∈out,if occupiedAll n heavy A (use o) then w o*event (M o) T*Y o else 0)-
      (∑o∈out,if regularChoices n heavy A D T (use o) then w o*event (M o) T*Y o else 0)|≤
      K * badMass out w M T (fun o=>defect n heavy D A T (M o)) := by
  classical
  rw [←Finset.sum_sub_distrib,badMass,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro o ho
  have p : 0≤w o*event (M o) T:=mul_nonneg (wp _ ho) (by unfold event;split <;> norm_num)
  have kp := (abs_nonneg _).trans (bounded o ho)
  by_cases r : regularChoices n heavy A D T (use o)
  · rw [if_pos r,if_pos (gates_regular r),sub_self,abs_zero]
    split <;> positivity
  by_cases al : occupiedAll n heavy A (use o)
  · rw [if_neg r,if_pos al,sub_zero,if_pos (irregular_witness (admitted _ ho) al r),abs_mul,abs_of_nonneg p,mul_comm K]
    exact mul_le_mul_of_nonneg_left (bounded o ho) p
  · rw [if_neg al,if_neg r,sub_self,abs_zero]
    split <;> positivity


end
end NoFourCircle.ThirdLayer.LocalProbeLoss
