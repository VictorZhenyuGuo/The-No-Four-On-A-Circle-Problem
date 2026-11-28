import NoFourOnACircleV3_1_AxisVacancy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace NoFourCircle.ThirdLayer.TwoAxisRoots
open AxisVacancy
open scoped BigOperators Finset
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Chord := Site×Site

private def coord (n : ℕ) : Finset ℤ := (Finset.range n).image (fun j : ℕ=>(j:ℤ))
private theorem coord_card (n : ℕ) : (coord n).card≤n := by
  simpa [coord] using Finset.card_image_le (s:=Finset.range n) (f:=fun j : ℕ=>(j:ℤ))

def grid (n : ℕ) : Finset Site := (coord n).product (coord n)

theorem grid_card (n : ℕ) : (grid n).card≤n^2 := by
  change ((coord n) ×ˢ (coord n)).card≤n^2
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul (coord_card n) (coord_card n)

theorem line_card (n : ℕ) (d : Direction) (h : d≠(0,0)) (p : Site) :
    ((grid n).filter (fun q=>aligned d p q)).card≤n := by
  classical
  by_cases hx : d.1=0
  · have dy : d.2≠0 := by rintro y; exact h (Prod.ext hx y)
    apply le_trans _ (coord_card n)
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro a ha; exact (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2
    · intro a ha b hb same
      have eqs := (Finset.mem_filter.mp ha).2
      have eqt := (Finset.mem_filter.mp hb).2
      simp only [aligned,decide_eq_true_eq,hx,zero_mul] at eqs eqt
      have z := mul_left_cancel₀ dy (eqs.symm.trans eqt)
      exact Prod.ext (by omega) same
  · apply le_trans _ (coord_card n)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro a ha; exact (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    · intro a ha b hb same
      have e := (Finset.mem_filter.mp ha).2
      have f := (Finset.mem_filter.mp hb).2
      simp only [aligned,decide_eq_true_eq] at e f
      change a.1=b.1 at same
      rw [same] at e
      exact Prod.ext same (by
        have q := mul_left_cancel₀ hx (e.trans f.symm)
        omega)

def endpoint (b : Bool) (e : Chord) : Site := if b then e.2 else e.1

private theorem endpoint_grid {n : ℕ} {heavy : Site→Site→Bool} {a : Axis} {e : Chord}
    (h : e∈reflectedPairs (grid n) heavy a) (b : Bool) : endpoint b e∈grid n := by
  obtain ⟨p,q,_⟩ := (mem_pairs _ _ _ _).1 h
  cases b <;> assumption

/-- Fixing the reflected old partner also fixes the root, since the
perpendicular bisector is symmetric in its two endpoints. -/
theorem endpoint_injective {n : ℕ} {heavy : Site→Site→Bool} {a : Axis} (b : Bool) :
    Set.InjOn (endpoint b) (reflectedPairs (grid n) heavy a : Set Chord) := by
  intro e he f hf eq
  have ae := ((mem_pairs _ _ _ _).1 he).2.2.2.2
  have af := ((mem_pairs _ _ _ _).1 hf).2.2.2.2
  cases b
  · change e.1=f.1 at eq
    rw [eq] at ae
    exact Prod.ext eq (ProbeGraph.opposite_unique (ae.trans af.symm))
  · change e.2=f.2 at eq
    rw [ProbeGraph.axis_symmetric e.1 e.2,eq] at ae
    rw [ProbeGraph.axis_symmetric f.1 f.2] at af
    exact Prod.ext (ProbeGraph.opposite_unique (ae.trans af.symm)) eq

private def near (dirs : Finset Direction) (p q : Site) : Prop :=
  p=q ∨ ∃ d∈dirs,aligned d p q=true

private theorem near_card (n : ℕ) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (p : Site) :
    ((grid n).filter (fun q=>near dirs p q)).card ≤ 1+dirs.card*n := by
  classical
  have incl : (grid n).filter (fun q=>near dirs p q) ⊆
      {p} ∪ dirs.biUnion (fun d=>(grid n).filter (fun q=>aligned d p q)) := by
    intro q h
    obtain ⟨g,eq|⟨d,hd,e⟩⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (by simp [eq])
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨g,e⟩⟩)
  have c := Finset.card_le_card incl
  have u := Finset.card_union_le ({p}:Finset Site) (dirs.biUnion (fun d=>(grid n).filter (fun q=>aligned d p q)))
  have z := Finset.card_biUnion_le (s:=dirs) (t:=fun d=>(grid n).filter (fun q=>aligned d p q))
  have b := Finset.sum_le_sum (fun d hd=>line_card n d (nz d hd) p)
  simpa using c.trans (u.trans (Nat.add_le_add_left (z.trans b) _))

/-- This includes cross-root coincidences as well as the unintended
heavy directions among root and partner sites. -/
def Exceptional (dirs : Finset Direction) (e f : Chord) : Prop :=
  ∃ i j : Bool, near dirs (endpoint i e) (endpoint j f)

private theorem pull_card (n : ℕ) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0))
    (heavy : Site→Site→Bool) (a : Axis) (p : Site) (b : Bool) :
    ((reflectedPairs (grid n) heavy a).filter (fun f=>near dirs p (endpoint b f))).card≤1+dirs.card*n := by
  classical
  apply le_trans _ (near_card n dirs nz p)
  apply Finset.card_le_card_of_injOn (endpoint b)
  · intro e he
    obtain ⟨pair,close⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨endpoint_grid pair b,close⟩
  · intro e he f hf
    exact endpoint_injective b (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1

/-- For a fixed first root, at most 4(1 + |dirs| n) second roots are
exceptional, including coincidences with either reflected partner. -/
theorem exceptional_per_root (n : ℕ) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0))
    (heavy : Site→Site→Bool) (a : Axis) (e : Chord) :
    ((reflectedPairs (grid n) heavy a).filter (fun f=>Exceptional dirs e f)).card≤4*(1+dirs.card*n) := by
  classical
  let F := fun ij : Bool×Bool => (reflectedPairs (grid n) heavy a).filter
    (fun f=>near dirs (endpoint ij.1 e) (endpoint ij.2 f))
  have incl : (reflectedPairs (grid n) heavy a).filter (fun f=>Exceptional dirs e f) ⊆
      Finset.univ.biUnion F := by
    intro f hf
    obtain ⟨pair,i,j,near⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_filter.mpr ⟨pair,near⟩⟩
  have b := Finset.sum_le_sum (s:=(Finset.univ : Finset (Bool×Bool))) (fun ij _=>
    pull_card n dirs nz heavy a (endpoint ij.1 e) ij.2)
  exact (Finset.card_le_card incl).trans ((Finset.card_biUnion_le (s:=Finset.univ) (t:=F)).trans
    (by simpa [F] using b))

/-- The summand of the actual axis load for the first endpoint.
The second endpoint is its uniquely determined old partner. -/
def summand (m : Model) (a : Axis) (S T : List Site) (e : Chord) : ℚ :=
  if requiresAxis m.heavy (S++T) e.1 a then m.actual S T e.1 else 0

private theorem summand_off (m : Model) (a : Axis) (S T : List Site) (e : Chord)
    (axis : ProbeGraph.axisOf e.1 e.2=a) (miss : e.2∉S++T) : summand m a S T e=0 := by
  unfold summand
  apply if_neg
  rintro ⟨u,hit,_,_,eq⟩
  have same := ProbeGraph.opposite_unique (eq.trans axis.symm)
  exact miss (same ▸ hit)

private theorem abs_summand (m : Model) (a : Axis) (S T : List Site) (e : Chord) (W : ℚ)
    (W0 : 0≤W) (cap : |m.actual S T e.1|≤W) : |summand m a S T e|≤W := by
  unfold summand
  split
  · exact cap
  · simpa using W0

/-- Absolute contribution per root pair. This also handles the diagonal,
where the two old-site indicators represent the same compulsory site. -/
theorem per_pair {Ω : Type*} (O : Finset Ω) (mass : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (a : Axis) (e f : Chord) (W K : ℚ)
    (ww : 0≤W) (μ0 : ∀o∈O,0≤mass o)
    (Ae : ProbeGraph.axisOf e.1 e.2=a) (Af : ProbeGraph.axisOf f.1 f.2=a)
    (cap : ∀o∈O, |m.actual (S o) (T o) e.1|≤W ∧ |m.actual (S o) (T o) f.1|≤W)
    (law : (∑o∈O,if e.2∈S o++T o ∧ f.2∈S o++T o then mass o else 0)≤K) :
    |∑o∈O,mass o*(summand m a (S o) (T o) e*summand m a (S o) (T o) f)| ≤ W^2*K := by
  calc
    _ ≤ ∑o∈O, |mass o*(summand m a (S o) (T o) e*summand m a (S o) (T o) f)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑o∈O, W^2*(if e.2∈S o++T o ∧ f.2∈S o++T o then mass o else 0) := by
      apply Finset.sum_le_sum
      intro o ho
      by_cases eHit : e.2∈S o++T o
      · by_cases fHit : f.2∈S o++T o
        · rw [if_pos ⟨eHit,fHit⟩, abs_mul,abs_of_nonneg (μ0 _ ho),abs_mul,mul_comm (W^2)]
          apply mul_le_mul_of_nonneg_left _ (μ0 _ ho)
          rw [sq]
          exact mul_le_mul (abs_summand _ _ _ _ _ _ ww (cap _ ho).1)
            (abs_summand _ _ _ _ _ _ ww (cap _ ho).2) (abs_nonneg _) ww
        · simp [fHit,summand_off _ _ _ _ _ Af fHit]
      · simp [eHit,summand_off _ _ _ _ _ Ae eHit]
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left law (sq_nonneg W)

def meanPair {Ω : Type*} (O : Finset Ω) (mass : Ω→ℚ) (S T : Ω→List Site) (m : Model)
    (a : Axis) (e f : Chord) : ℚ :=
  ∑o∈O,mass o*(summand m a (S o) (T o) e*summand m a (S o) (T o) f)

theorem diagonal_loss_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site) (m : Model)
    (a : Axis) (n : ℕ) (np : 0<n) (W K : ℚ) (ww : 0≤W) (k0 : 0≤K)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀p∈grid n, |m.actual (S o) (T o) p|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n) :
    (∑e∈reflectedPairs (grid n) m.heavy a, |meanPair O μ S T m a e e|)/(n:ℚ)^2 ≤ W^2*K/n := by
  let A := reflectedPairs (grid n) m.heavy a
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by
    exact_mod_cast (pair_count (grid n) m.heavy a).trans (grid_card n)
  have pt (e) (he : e∈A) : |meanPair O μ S T m a e e|≤W^2*(K/n) := by
    have ax := ((mem_pairs _ _ _ _).1 he).2.2.2.2
    exact per_pair O μ S T m a e e W (K/n) ww μ0 ax ax (fun o ho=>⟨cap o ho _ ((mem_pairs ..).mp he).1,cap o ho _ ((mem_pairs ..).mp he).1⟩) (by simpa using one e.2)
  have agg := Finset.sum_le_sum pt
  rw [Finset.sum_const,nsmul_eq_mul] at agg
  have ns := mul_le_mul_of_nonneg_right sz (mul_nonneg (sq_nonneg W) (div_nonneg k0 nr.le))
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  exact (agg.trans ns).trans_eq (by ring)


theorem diagonal_loss {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site) (m : Model)
    (a : Axis) (n : ℕ) (np : 0<n) (W K : ℚ) (ww : 0≤W) (k0 : 0≤K)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀p, |m.actual (S o) (T o) p|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n) :
    (∑e∈reflectedPairs (grid n) m.heavy a, |meanPair O μ S T m a e e|)/(n:ℚ)^2 ≤ W^2*K/n :=
  diagonal_loss_on O μ S T m a n np W K ww k0 μ0 (fun o ho p _=>cap o ho p) one

/-- The second diagonal loss: the roots have distinct compulsory old
partners, but a cross-root coincidence or extra heavy chord. Their two
prescribed old sites cost the two-site probability. -/
theorem distinct_exception_loss_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ)
    (np : 0<n) (W K : ℚ) (ww : 0≤W) (μ0 : ∀o∈O,0≤μ o)
    (cap : ∀o∈O,∀p∈grid n, |m.actual (S o) (T o) p|≤W)
    (two : ∀p q, p≠q →
        (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    let A := reflectedPairs (grid n) m.heavy a
    (∑e∈A, ∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 4*(1+(dirs.card:ℚ)*n)*W^2*K^2/(n:ℚ)^2 := by
  let A := reflectedPairs (grid n) m.heavy a
  let C (e : Chord) := A.filter (fun f=>f≠e ∧ Exceptional dirs e f)
  let L := W^2*(K/(n:ℚ))^2
  let cnt := 4*(1+(dirs.card:ℚ)*n)
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have L0 : 0≤L := by dsimp [L]; positivity
  have cardF (e : Chord) : ((C e).card:ℚ)≤cnt := by
    have sub : C e ⊆ A.filter (fun f=>Exceptional dirs e f) := fun f hf=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2.2⟩
    dsimp [cnt]
    exact_mod_cast (Finset.card_le_card sub).trans (exceptional_per_root n dirs nz m.heavy a e)
  have pt (e) (he : e∈A) (f) (hf : f∈C e) : |meanPair O μ S T m a e f|≤L := by
    have fA := (Finset.mem_filter.mp hf).1
    have ne : e.2≠f.2 := fun h=> (Finset.mem_filter.mp hf).2.1
      ((endpoint_injective true he fA h).symm)
    exact per_pair O μ S T m a e f W _ ww μ0 ((mem_pairs _ _ _ _).1 he).2.2.2.2
      ((mem_pairs _ _ _ _).1 fA).2.2.2.2 (fun o ho=>⟨cap o ho _ ((mem_pairs ..).mp he).1,cap o ho _ ((mem_pairs ..).mp fA).1⟩) (two _ _ ne)
  have inner (e) (he : e∈A) : (∑f∈C e, |meanPair O μ S T m a e f|)≤cnt*L := by
    have q := Finset.sum_le_sum (pt e he)
    rw [Finset.sum_const,nsmul_eq_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_right (cardF e) L0)
  have u := Finset.sum_le_sum inner
  rw [Finset.sum_const,nsmul_eq_mul] at u
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) m.heavy a).trans (grid_card n)
  have nn : 0≤cnt*L := by dsimp [cnt]; positivity
  have final := u.trans (mul_le_mul_of_nonneg_right sz nn)
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  apply final.trans_eq
  dsimp [L,cnt]
  field_simp

theorem distinct_exception_loss {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ)
    (np : 0<n) (W K : ℚ) (ww : 0≤W) (μ0 : ∀o∈O,0≤μ o)
    (cap : ∀o∈O,∀p, |m.actual (S o) (T o) p|≤W)
    (two : ∀p q, p≠q →
        (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    let A := reflectedPairs (grid n) m.heavy a
    (∑e∈A, ∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 4*(1+(dirs.card:ℚ)*n)*W^2*K^2/(n:ℚ)^2 :=
  distinct_exception_loss_on O μ S T m dirs nz a n np W K ww μ0 (fun o ho p _=>cap o ho p) two

/-- Exact change of index from the paper's gated sum over grid roots
to reflected pairs on the same geometric bisector. -/
theorem axis_load_eq (m : Model) (n : ℕ) (a : Axis) (S T : List Site)
    (nd : m.grid.Nodup) (box : m.grid.toFinset=grid n) (old : ∀v∈S++T,v∈grid n) :
    axisLoad m.heavy S T m.grid (m.raw S T) a =
      ∑e∈reflectedPairs (grid n) m.heavy a,summand m a S T e := by
  classical
  let A := reflectedPairs (grid n) m.heavy a
  let f (p : Site) := if requiresAxis m.heavy (S++T) p a then m.actual S T p else 0
  change (m.grid.map f).sum = A.sum (fun e=>f e.1)
  rw [←List.sum_toFinset _ nd,box]
  have sub : A.image Prod.fst ⊆ grid n := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact endpoint_grid he false
  have zeros (p) (hp : p∈grid n) (outside : p∉A.image Prod.fst) : f p=0 := by
    apply if_neg
    rintro ⟨q,hq,ne,heavy,ax⟩
    exact outside (Finset.mem_image.mpr ⟨(p,q),(mem_pairs _ _ _ _).mpr ⟨hp,old _ hq,ne.symm,heavy,ax⟩,rfl⟩)
  rw [←Finset.sum_subset sub zeros]
  exact Finset.sum_image (endpoint_injective false)

/-- Expand the true second moment. Shared vacancies and other dependence
remain inside the expectation defining each pair's summand. -/
theorem second_moment_eq {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (a : Axis) (n : ℕ) (nd : m.grid.Nodup) (box : m.grid.toFinset=grid n)
    (old : ∀o∈O,∀v∈S o++T o,v∈grid n) :
    (∑o∈O, μ o*(axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(n:ℚ))^2) =
      (∑e∈reflectedPairs (grid n) m.heavy a,∑f∈reflectedPairs (grid n) m.heavy a,
        meanPair O μ S T m a e f)/(n:ℚ)^2 := by
  let A := reflectedPairs (grid n) m.heavy a
  have swap : (∑e∈A,∑f∈A,meanPair O μ S T m a e f)=∑o∈O, μ o*
      ((∑e∈A,summand m a (S o) (T o) e)^2) := by
    unfold meanPair
    calc
      _ = ∑e∈A,∑o∈O,∑f∈A,μ o*(summand m a (S o) (T o) e*summand m a (S o) (T o) f) := by
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro o _
        simp only [sq,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
  rw [swap, div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [axis_load_eq m n a _ _ nd box (old _ ho),div_pow,div_eq_mul_inv,mul_assoc]

/-- Joint absolute error for both deletions in the actual second moment.
If W, K and 1+|dirs| are at most U≥1, the total is at most 5 U⁵/n.
One may take U=C H^a with any certified common envelope. -/
theorem both_losses_on {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ) (np : 0<n)
    (W K U : ℚ) (w0 : 0≤W) (k0 : 0≤K) (wu : W≤U) (ku : K≤U) (du : 1+(dirs.card:ℚ)≤U)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀p∈grid n, |m.actual (S o) (T o) p|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n)
    (two : ∀p q, p≠q → (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    let A := reflectedPairs (grid n) m.heavy a
    ((∑e∈A, |meanPair O μ S T m a e e|) +
      ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 5*U^5/n := by
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have d0 : (0:ℚ)≤dirs.card := by positivity
  have u1 : 1≤U := by linarith only [du,d0]
  have u0 : 0≤U := le_trans (by norm_num) u1
  have wd := pow_le_pow_left₀ w0 wu 2
  have wdk := mul_le_mul wd ku k0 (sq_nonneg U)
  have kU := pow_le_pow_left₀ k0 ku 2
  have wdk2 := mul_le_mul wd kU (sq_nonneg K) (sq_nonneg U)
  have rep := diagonal_loss_on O μ S T m a n np W K w0 k0 μ0 cap one
  have exc := distinct_exception_loss_on O μ S T m dirs nz a n np W K w0 μ0 cap two
  have hfrac : 1+(dirs.card:ℚ)*n≤U*n := by
    linarith only [mul_le_mul_of_nonneg_right du nr.le,n1]
  have diag : W^2*K/n≤U^5/n := by
    apply div_le_div_of_nonneg_right _ nr.le
    apply wdk.trans
    rw [←pow_succ]
    exact pow_le_pow_right₀ u1 (by decide)
  have cross : 4*(1+(dirs.card:ℚ)*n)*W^2*K^2/(n:ℚ)^2 ≤ 4*U^5/n := by
    apply (div_le_div_iff₀ (sq_pos_of_pos nr) nr).2
    have a1 := mul_le_mul hfrac wdk2 (mul_nonneg (sq_nonneg W) (sq_nonneg K))
      (mul_nonneg u0 nr.le)
    nlinarith only [mul_le_mul_of_nonneg_right a1 nr.le]
  have res := (add_le_add (rep.trans diag) (exc.trans cross))
  dsimp only
  rw [add_div]
  exact res.trans_eq (by ring)


theorem both_losses {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (a : Axis) (n : ℕ) (np : 0<n)
    (W K U : ℚ) (w0 : 0≤W) (k0 : 0≤K) (wu : W≤U) (ku : K≤U) (du : 1+(dirs.card:ℚ)≤U)
    (μ0 : ∀o∈O,0≤μ o) (cap : ∀o∈O,∀p, |m.actual (S o) (T o) p|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/n)
    (two : ∀p q, p≠q → (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/n)^2) :
    let A := reflectedPairs (grid n) m.heavy a
    ((∑e∈A, |meanPair O μ S T m a e e|) +
      ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f), |meanPair O μ S T m a e f|)/(n:ℚ)^2
      ≤ 5*U^5/n :=
  both_losses_on O μ S T m dirs nz a n np W K U w0 k0 wu ku du μ0 (fun o ho p _=>cap o ho p) one two

/-- Contributions from the two possible labels of a forced partner;
their sum is taken before squaring. -/
def referenceWeight (m : Model) (d : Direction) (e : Chord) : ℚ :=
  m.first*m.reference e.1 (.partner d false e.2)+m.second*m.reference e.1 (.partner d true e.2)

theorem reference_sum (m : Model) (n : ℕ) (d : Direction) (a : Axis)
    (nd : m.grid.Nodup) (box : m.grid.toFinset=grid n) :
    m.axisReference d a =
      (∑e∈reflectedPairs (grid n) (aligned d) a,referenceWeight m d e)/(m.n:ℚ)^2 := by
  classical
  unfold Model.axisReference FractionalClipping.total
  congr 1
  rw [←List.sum_toFinset _ nd,box]
  unfold reflectedPairs
  rw [Finset.sum_filter]
  rw [show (grid n).product (grid n) = (grid n) ×ˢ (grid n) from rfl,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  unfold FractionalClipping.total
  rw [←List.sum_toFinset _ nd,box]
  apply Finset.sum_congr rfl
  intro u _
  simp only [referenceWeight]
  by_cases h : u=p
  · simp [h]
  · simp [h,Ne.symm h]

/-- In the reference model the common vacancy factor multiplies every
pair once. Both diagonal classes below retain that shared factor. -/
theorem reference_losses (m : Model) (d : Direction) (a : Axis) (dirs : Finset Direction)
    (nz : ∀e∈dirs,e≠(0,0)) (n : ℕ) (np : 0<n) (U : ℚ) (du : 1+(dirs.card:ℚ)≤U)
    (vac : |1-m.occupancy a|≤1)
    (wcap : ∀e∈reflectedPairs (grid n) (aligned d) a, |referenceWeight m d e|≤U) :
    let A := reflectedPairs (grid n) (aligned d) a
    let term := fun e f => |(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f|
    ((∑e∈A,term e e) + ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f),term e f)/(n:ℚ)^4 ≤
      5*U^3/n := by
  let A := reflectedPairs (grid n) (aligned d) a
  let term := fun e f => |(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f|
  let C := fun e=>A.filter (fun f=>f≠e ∧ Exceptional dirs e f)
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have d0 : (0:ℚ)≤dirs.card := by positivity
  have u1 : 1≤U := by linarith only [du,d0]
  have u0 : 0≤U := (by norm_num : (0:ℚ)≤1).trans u1
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) (aligned d) a).trans (grid_card n)
  have cap (e) (he : e∈A) (f) (hf : f∈A) : term e f≤U^2 := by
    dsimp [term]
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul ((mul_le_mul vac (wcap e he) (abs_nonneg _) (by norm_num)).trans_eq (one_mul U))
      (wcap f hf) (abs_nonneg _) u0
  have small (e) : ((C e).card:ℚ)≤4*U*n := by
    have sub : C e ⊆ A.filter (fun f=>Exceptional dirs e f) := fun f hf=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2.2⟩
    have g : ((C e).card:ℚ)≤4*(1+(dirs.card:ℚ)*n) := by
      exact_mod_cast (Finset.card_le_card sub).trans (exceptional_per_root n dirs nz (aligned d) a e)
    linarith only [g,n1,mul_le_mul_of_nonneg_right du nr.le]
  have diag := Finset.sum_le_sum (s:=A) (fun e he=>cap e he e he)
  rw [Finset.sum_const,nsmul_eq_mul] at diag
  have diag' := diag.trans (mul_le_mul_of_nonneg_right sz (sq_nonneg U))
  have node (e) (he : e∈A) : (∑f∈C e,term e f)≤4*U*n*U^2 := by
    have z := Finset.sum_le_sum (s:=C e) (fun f hf=>cap e he f (Finset.mem_filter.mp hf).1)
    rw [Finset.sum_const,nsmul_eq_mul] at z
    exact z.trans (mul_le_mul_of_nonneg_right (small e) (sq_nonneg U))
  have exc := Finset.sum_le_sum node
  rw [Finset.sum_const,nsmul_eq_mul] at exc
  have cash := add_le_add diag' (exc.trans (mul_le_mul_of_nonneg_right sz (by positivity)))
  dsimp only
  apply (div_le_div_iff₀ (pow_pos nr _) nr).2
  have mon := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le u1 n1) (by positivity : 0≤(n:ℚ)^3*U^2)
  nlinarith only [mul_le_mul_of_nonneg_right cash nr.le,mon]

def retained (dirs : Finset Direction) (A : Finset Chord) (h : Chord→Chord→ℚ) :=
  ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ ¬Exceptional dirs e f),h e f

private theorem erased_partition {X : Type} [DecidableEq X] (A : Finset X) (e : X) (he : e∈A)
    (P : X→Prop) [DecidablePred P] (f : X→ℚ) :
    (∑j∈A,f j)-(∑j∈A.filter (fun j=>j≠e ∧ ¬P j),f j) =
      f e+(∑j∈A.filter (fun j=>j≠e ∧ P j),f j) := by
  classical
  have p := Finset.sum_filter_add_sum_filter_not (A.erase e) P f
  have pos : (A.erase e).filter P=A.filter (fun j=>j≠e ∧ P j) := by
    ext q; simp only [Finset.mem_filter,Finset.mem_erase]; tauto
  have neg : (A.erase e).filter (fun j=>¬P j)=A.filter (fun j=>j≠e ∧ ¬P j) := by
    ext q; simp only [Finset.mem_filter,Finset.mem_erase]; tauto
  rw [pos,neg] at p
  rw [← Finset.sum_erase_add A f he,←p]
  ring

private theorem row_triangle {X : Type} (A : Finset X) (x y t : X→ℚ)
    (h : ∀i∈A,|x i-y i|≤t i) :
    |A.sum x-A.sum y|≤A.sum t := by
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

private theorem omitted_abs (dirs : Finset Direction) (A : Finset Chord) (h : Chord→Chord→ℚ) :
    |(∑e∈A,∑f∈A,h e f)-retained dirs A h|≤
    (∑e∈A,|h e e|)+(∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f),|h e f|) := by
  let bad e := A.filter (fun f=>f≠e ∧ Exceptional dirs e f)
  let good e := A.filter (fun f=>f≠e ∧ ¬Exceptional dirs e f)
  let x e := A.sum (h e)
  let y e := (good e).sum (h e)
  let z e := (bad e).sum (fun f=>|h e f|)
  have row (e) (he : e∈A) : |x e-y e| ≤ |h e e|+z e := by
    change |A.sum (h e)-(good e).sum (h e)|≤_
    have eq := erased_partition A e he (Exceptional dirs e) (h e)
    change A.sum (h e)-(good e).sum (h e) = h e e+(bad e).sum (h e) at eq
    rw [eq]
    have p1 : |h e e + (bad e).sum (h e)| ≤ |h e e|+|(bad e).sum (h e)| := abs_add_le _ _
    have p2 : |(bad e).sum (h e)| ≤ z e := Finset.abs_sum_le_sum_abs (h e) (bad e)
    exact p1.trans (add_le_add le_rfl p2)
  change |A.sum x-A.sum y| ≤ A.sum (fun e=>|h e e|)+A.sum z
  rw [← Finset.sum_add_distrib]
  exact row_triangle A x y _ row

theorem scaled_omit (dirs : Finset Direction) (A : Finset Chord) (h : Chord→Chord→ℚ)
    (q : ℚ) (q0 : 0≤q) :
    |(∑e∈A,∑f∈A,h e f)/q-retained dirs A h/q|≤
      ((∑e∈A,|h e e|)+(∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f),|h e f|))/q := by
  rw [←sub_div,abs_div,abs_of_nonneg q0]
  exact div_le_div_of_nonneg_right (omitted_abs dirs A h) q0

theorem reference_second (m : Model) (n : ℕ) (d : Direction) (a : Axis)
    (nd : m.grid.Nodup) (box : m.grid.toFinset=grid n) :
    let A := reflectedPairs (grid n) (aligned d) a
    (1-m.occupancy a)*(m.axisReference d a)^2 =
      (∑e∈A,∑f∈A,(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f)/(m.n:ℚ)^4 := by
  rw [reference_sum m n d a nd box]
  dsimp only
  rw [div_pow, ←pow_mul, ←mul_div_assoc]
  congr 1
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- The j=2 bisector comparison in Lemma 5.1 reduces to the regular-root
sum in the two experiments. The shared vacancy at the reference axis is
inserted once, including on exceptional pairs. -/
theorem transfer_of_regular {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (m : Model) (dirs : Finset Direction) (nz : ∀d∈dirs,d≠(0,0)) (d : Direction) (a : Axis)
    (np : 0<m.n) (W K U ε : ℚ) (w0 : 0≤W) (k0 : 0≤K) (wu : W≤U) (ku : K≤U)
    (du : 1+(dirs.card:ℚ)≤U) (nd : m.grid.Nodup) (box : m.grid.toFinset=grid m.n)
    (old : ∀o∈O,∀v∈S o++T o,v∈grid m.n) (μ0 : ∀o∈O,0≤μ o)
    (cap : ∀o∈O,∀p, |m.actual (S o) (T o) p|≤W)
    (one : ∀p, (∑o∈O,if p∈S o++T o then μ o else 0)≤K/m.n)
    (two : ∀p q, p≠q → (∑o∈O,if p∈S o++T o ∧ q∈S o++T o then μ o else 0)≤(K/m.n)^2)
    (vac : |1-m.occupancy a|≤1)
    (wcap : ∀e∈reflectedPairs (grid m.n) (aligned d) a, |referenceWeight m d e|≤U)
    (regular : |retained dirs (reflectedPairs (grid m.n) m.heavy a) (meanPair O μ S T m a)/(m.n:ℚ)^2-
      retained dirs (reflectedPairs (grid m.n) (aligned d) a)
        (fun e f=>(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f)/(m.n:ℚ)^4|≤ε) :
    |(∑o∈O, μ o*(axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(m.n:ℚ))^2)-
      (1-m.occupancy a)*(m.axisReference d a)^2| ≤ ε+(5*U^5+5*U^3)/m.n := by
  let A := reflectedPairs (grid m.n) m.heavy a
  let B := reflectedPairs (grid m.n) (aligned d) a
  let v := meanPair O μ S T m a
  let f := fun e f=>(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f
  have errorA := (scaled_omit dirs A v ((m.n:ℚ)^2) (by positivity)).trans
    (both_losses O μ S T m dirs nz a m.n np W K U w0 k0 wu ku du μ0 cap one two)
  have errorB := (scaled_omit dirs B f ((m.n:ℚ)^4) (by positivity)).trans
    (reference_losses m d a dirs nz m.n np U du vac wcap)
  rw [second_moment_eq O μ S T m a m.n nd box old, reference_second m m.n d a nd box]
  change |(∑e∈A,∑u∈A,v e u)/(m.n:ℚ)^2-(∑e∈B,∑u∈B,f e u)/(m.n:ℚ)^4|≤_
  change |retained dirs A v/(m.n:ℚ)^2-retained dirs B f/(m.n:ℚ)^4|≤ε at regular
  rw [abs_le] at errorA errorB regular ⊢
  rw [add_div]
  constructor <;> linarith only [errorA.1,errorA.2,errorB.1,errorB.2,regular.1,regular.2]

end
end NoFourCircle.ThirdLayer.TwoAxisRoots
