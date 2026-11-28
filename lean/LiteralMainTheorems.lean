import NoFourOnACircleV3_3_Paper

/- A separate specification of the object in the abstract: finite sets of
integer grid sites, nonzero normals for lines, and strictly positive radii. -/
namespace LiteralMainTheorems
open NoFourCircle
open NoFourCircle.EuclideanSemantics
noncomputable section
attribute [local instance] Classical.propDecidable

def legal (X : Finset GridPoint) : Prop :=
  (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (X.filter (fun p => a * p.x + b * p.y = c)).card ≤ 3) ∧
  (∀ x y r : ℝ, 0 < r →
    (X.filter (fun p => ((p.x:ℝ)-x)^2 + ((p.y:ℝ)-y)^2 = r^2)).card ≤ 3)

def board (n m : ℕ) : Finset GridPoint := (rectanglePoints n m).toFinset

theorem mem_board {n m : ℕ} {p : GridPoint} : p ∈ board n m ↔
    0 ≤ p.x ∧ p.x < (n:ℤ) ∧ 0 ≤ p.y ∧ p.y < (m:ℤ) := by
  simpa [board] using (mem_rectanglePoints_iff (n:=n) (m:=m) (p:=p))

def maximum (n m : ℕ) : ℕ := ((board n m).powerset.filter legal).sup Finset.card

theorem geometric_equivalence (xs : List GridPoint) :
    CapacityAdmissible xs ↔ xs.Nodup ∧ legal xs.toFinset := by
  constructor
  · rintro ⟨nd,lines,circles⟩
    exact ⟨nd,lines,fun x y r _ => circles x y (r^2)⟩
  · rintro ⟨nd,lines,circles⟩
    refine ⟨nd,lines,?_⟩
    intro x y q
    by_cases h : 0 < q
    · have this := circles x y (Real.sqrt q) (Real.sqrt_pos.2 h)
      simpa only [Real.sq_sqrt h.le,OnRealCircle] using this
    · apply (Finset.card_le_card ?_).trans (lines 1 0 x (Or.inl one_ne_zero))
      intro p hp
      obtain ⟨hin,eq⟩ := Finset.mem_filter.mp hp
      change ((p.x:ℝ)-x)^2 + ((p.y:ℝ)-y)^2 = q at eq
      have hx : ((p.x:ℝ)-x)^2=0 := by
        nlinarith only [eq,le_of_not_gt h,sq_nonneg ((p.y:ℝ)-y),sq_nonneg ((p.x:ℝ)-x)]
      have zero := (sq_eq_zero_iff).mp hx
      exact Finset.mem_filter.mpr ⟨hin, by simpa using sub_eq_zero.mp zero⟩

/-- Both directions: arbitrary unordered feasible subsets are bounded, and
an admissible unordered winner attains the maximum. -/
theorem maximum_eq (n m : ℕ) : maximum n m = rectF n m := by
  obtain ⟨attained,all⟩ := rectF_spec_capacity n m
  apply le_antisymm
  · apply Finset.sup_le
    intro X hx
    obtain ⟨hxB,good⟩ := Finset.mem_filter.mp hx
    let xs := hostOf n m (fun p => decide (p∈X))
    obtain ⟨sub,nd,mem⟩ := hostOf_spec n m (fun p => decide (p∈X))
    have eq : xs.toFinset=X := by
      ext p
      rw [List.mem_toFinset,mem,decide_eq_true_eq]
      refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
      exact mem_board.mp (Finset.mem_powerset.mp hxB hp)
    have hcap := (geometric_equivalence xs).mpr ⟨nd,eq.symm ▸ good⟩
    have val := all xs sub hcap
    rwa [←List.toFinset_card_of_nodup nd,eq] at val
  · obtain ⟨xs,sub,cap,eq⟩ := attained
    obtain ⟨nd,good⟩ := (geometric_equivalence xs).mp cap
    rw [←eq,←List.toFinset_card_of_nodup nd]
    apply Finset.le_sup (f:=Finset.card)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (fun _ hp => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hp))),good⟩

theorem square_statement : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    5*(n:ℝ)/2-C*n/Real.log n ≤ (maximum n n:ℝ) ∧ maximum n n ≤ (5*n-3)/2 := by
  simpa only [maximum_eq, F] using PaperStatements.square_rate

theorem rectangle_statement : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m,
    |(maximum n m:ℝ)-min (3*(m:ℝ)) ((n:ℝ)+3*m/2)| ≤ C*m/Real.log m := by
  obtain ⟨C,pos,M,all⟩ := PaperStatements.rectangle_asymptotic
  refine ⟨C,pos,M,?_⟩
  intro m hm n hn
  obtain ⟨lo,hi⟩ := all m hm n hn
  rw [maximum_eq]
  change _ ≤ min (3*(m:ℝ)) ((n:ℝ)+3*m/2) at hi
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  unfold PaperStatements.rectangleLeading at lo
  linarith

end

open Filter
open scoped Topology

/-- The square grid with exactly the named rows removed. -/
def hostWithoutRows (n : ℕ) (removed : Finset ℕ) : List GridPoint :=
  hostOf n n (fun p => decide (p.y.toNat ∉ removed))

theorem mem_hostWithoutRows {n : ℕ} {removed : Finset ℕ} {p : GridPoint} :
    p ∈ hostWithoutRows n removed ↔ p ∈ board n n ∧ p.y.toNat ∉ removed := by
  rw [mem_board]
  simpa only [hostWithoutRows, decide_eq_true_eq] using
    (hostOf_spec n n (fun q => decide (q.y.toNat ∉ removed))).2.2 p

private def gridPair : ℕ × ℕ ↪ GridPoint where
  toFun z := ⟨z.1, z.2⟩
  inj' := by
    intro a b eq
    exact Prod.ext (Int.ofNat.inj (congrArg GridPoint.x eq))
      (Int.ofNat.inj (congrArg GridPoint.y eq))

/-- The aggregate host predicate used in the probability bounds applies to
every explicit choice of deleted row indices, including both extreme choices. -/
theorem hostWithoutRows_prescribed {n : ℕ} (removed : Finset ℕ)
    (inside : removed ⊆ Finset.range n) :
    PrescribedRowHost n removed.card (hostWithoutRows n removed) := by
  let kept := Finset.range n \ removed
  have kept_card : kept.card = n - removed.card := by
    simpa only [kept, Finset.card_range] using Finset.card_sdiff_of_subset inside
  have cells : (hostWithoutRows n removed).toFinset =
      ((Finset.range n) ×ˢ kept).map gridPair := by
    ext p
    constructor
    · intro hp
      obtain ⟨box, keep⟩ := mem_hostWithoutRows.mp (List.mem_toFinset.mp hp)
      obtain ⟨x0, xn, y0, yn⟩ := mem_board.mp box
      apply Finset.mem_map.mpr
      refine ⟨(p.x.toNat, p.y.toNat), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), keep⟩⟩, ?_⟩
      change (⟨(p.x.toNat:ℤ),(p.y.toNat:ℤ)⟩ : GridPoint) = p
      rw [Int.toNat_of_nonneg x0, Int.toNat_of_nonneg y0]
    · intro hp
      obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hyr, keep⟩ := Finset.mem_sdiff.mp hy
      apply List.mem_toFinset.mpr
      apply mem_hostWithoutRows.mpr
      change (⟨(x:ℤ),(y:ℤ)⟩ : GridPoint) ∈ board n n ∧ (y:ℤ).toNat ∉ removed
      have xn : x < n := Finset.mem_range.mp hx
      have yn : y < n := Finset.mem_range.mp hyr
      refine ⟨mem_board.mpr ?_, by simpa using keep⟩
      change 0 ≤ (x:ℤ) ∧ (x:ℤ) < n ∧ 0 ≤ (y:ℤ) ∧ (y:ℤ) < n
      omega
  obtain ⟨sub, nd, _⟩ := hostOf_spec n n (fun p => decide (p.y.toNat ∉ removed))
  change (hostWithoutRows n removed).Nodup at nd
  have length_eq : (hostWithoutRows n removed).length = n * (n - removed.card) := by
    rw [← List.toFinset_card_of_nodup nd, cells, Finset.card_map, Finset.card_product,
      Finset.card_range, kept_card]
  let ys := distinctCoordinates ((hostWithoutRows n removed).map GridPoint.y)
  have coords : ys.toFinset ⊆ kept.image Int.ofNat := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((mem_distinctCoordinates _).mp (List.mem_toFinset.mp hy))
    obtain ⟨box, keep⟩ := mem_hostWithoutRows.mp hp
    obtain ⟨_, _, y0, yn⟩ := mem_board.mp box
    exact Finset.mem_image.mpr ⟨p.y.toNat, Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), keep⟩, Int.toNat_of_nonneg y0⟩
  have count := Finset.card_le_card coords
  rw [List.toFinset_card_of_nodup (distinctCoordinates_nodup _),
    Finset.card_image_of_injective _ Int.ofNat_injective, kept_card] at count
  change ys.length ≤ n - removed.card at count
  have within : removed.card ≤ n := by simpa using Finset.card_le_card inside
  exact ⟨sub, length_eq, by change ys.length + removed.card ≤ n; omega⟩

/-- One error constant and threshold work for every choice of row indices. -/
theorem prescribed_rows_rate : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ removed : Finset ℕ, removed ⊆ Finset.range n →
    let leading := PaperStatements.rectangleLeading n (n - removed.card)
    let value : ℝ := hostMaximum (hostWithoutRows n removed)
    0 ≤ leading - value ∧ leading - value ≤ C*n/Real.log n := by
  obtain ⟨C, positive, N, estimate⟩ := PaperStatements.empty_rows_rate
  refine ⟨C, positive, N, ?_⟩
  intro n hn removed inside
  have bound : removed.card ≤ n := by simpa using Finset.card_le_card inside
  exact (estimate n hn removed.card bound).2 _ (hostWithoutRows_prescribed removed inside)

/-- The relative deficit limit for a sequence of explicitly specified deleted rows. -/
theorem prescribed_rows_limit (removed : ℕ → Finset ℕ)
    (inside : ∀ᶠ n in atTop, removed n ⊆ Finset.range n)
    (small : (fun n => ((removed n).card : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)))
    (large : (fun n : ℕ => (n:ℝ)/Real.log n) =o[atTop] (fun n => ((removed n).card : ℝ))) :
    Tendsto (fun n : ℕ => (5*(n:ℝ)/2 - (hostMaximum (hostWithoutRows n (removed n)) : ℝ))
      / ((removed n).card : ℝ)) atTop (𝓝 (3/2 : ℝ)) := by
  apply PaperStatements.prescribed_empty_rows_little_o_limit (fun n => (removed n).card)
    (fun n => hostWithoutRows n (removed n)) small large
  exact inside.mono (fun n h => hostWithoutRows_prescribed (removed n) h)

end LiteralMainTheorems

namespace LiteralMainTheorems.Bisectors
open NoFourCircle.ProbeGraph

/-- The complete Euclidean perpendicular bisector as a set of real points. -/
def realBisector (p q : Site) : Set (ℝ × ℝ) :=
  {z | (z.1-p.1)^2 + (z.2-p.2)^2 = (z.1-q.1)^2 + (z.2-q.2)^2}

private def linear (p q : Site) (x y : ℝ) : Prop :=
  ((q.1:ℝ)-p.1)*(x-p.1-q.1) + ((q.2:ℝ)-p.2)*(y-p.2-q.2)=0

private theorem distance_linear (p q : Site) (z : ℝ × ℝ) :
    z ∈ realBisector p q ↔ linear p q (2*z.1) (2*z.2) := by
  change _^2 + _^2 = _^2 + _^2 ↔ _ * _ + _ * _ = 0
  constructor <;> intro h <;> linarith only [h]

private theorem trace (p q t : Site) : axisOf p q t ↔ linear p q t.1 t.2 := by
  unfold axisOf linear
  exact_mod_cast Iff.rfl

/-- The doubled midpoint and its translate by an integral tangent vector
span the real line when the chord is nondegenerate. -/
private theorem extend {p q r s : Site} (ne : p ≠ q)
    (incl : ∀t,axisOf p q t → axisOf r s t)
    {x y : ℝ} (on : linear p q x y) : linear r s x y := by
  let mid := doubledMid p q
  let t : Site := (mid.1-(q.2-p.2), mid.2+(q.1-p.1))
  have first := incl mid (midpoint_on_axis p q)
  have second := incl t (by unfold axisOf; dsimp [t,mid,doubledMid]; ring)
  have base := (trace r s mid).mp first
  have next := (trace r s t).mp second
  have nz : (q.1:ℝ) - p.1 ≠ 0 ∨ (q.2:ℝ) - p.2 ≠ 0 := by
    by_contra! h
    apply ne
    apply Prod.ext
    · exact_mod_cast (sub_eq_zero.mp h.1).symm
    · exact_mod_cast (sub_eq_zero.mp h.2).symm
  unfold linear at base next on ⊢
  dsimp [t,mid,doubledMid] at next base
  push_cast at next base
  have par : ((s.2:ℝ)-r.2)*((q.1:ℝ)-p.1) - ((s.1:ℝ)-r.1)*((q.2:ℝ)-p.2)=0 := by
    linear_combination next - base
  rw [show ((s.1:ℝ)-r.1)*(x-r.1-s.1)+((s.2:ℝ)-r.2)*(y-r.2-s.2) =
      ((s.1:ℝ)-r.1)*(x-p.1-q.1)+((s.2:ℝ)-r.2)*(y-p.2-q.2) by linear_combination base]
  rcases nz with h|h
  · apply (mul_eq_zero.mp (show ((q.1:ℝ)-p.1)*_ = 0 by
      linear_combination ((s.1:ℝ)-r.1)*on+(y-p.2-q.2)*par)).resolve_left h
  · apply (mul_eq_zero.mp (show ((q.2:ℝ)-p.2)*_ = 0 by
      linear_combination ((s.2:ℝ)-r.2)*on-(x-p.1-q.1)*par)).resolve_left h

/-- Equality of probe axes is precisely equality of the full Euclidean bisectors. -/
theorem axis_eq_iff (p q r s : Site)
    (hpq : p ≠ q) (hrs : r ≠ s) :
    axisOf p q = axisOf r s ↔ realBisector p q = realBisector r s := by
  constructor
  · intro h
    ext z
    rw [distance_linear,distance_linear]
    exact ⟨extend hpq (fun t h1 => h ▸ h1), extend hrs (fun t h2 => h.symm ▸ h2)⟩
  · intro h
    funext t
    apply propext
    let z : ℝ × ℝ := ((t.1:ℝ)/2,(t.2:ℝ)/2)
    have same : z ∈ realBisector p q ↔ z ∈ realBisector r s := by rw [h]
    rw [distance_linear,distance_linear] at same
    dsimp [z] at same
    rw [show 2*((t.1:ℝ)/2)=(t.1:ℝ) by ring,show 2*((t.2:ℝ)/2)=(t.2:ℝ) by ring] at same
    exact (trace p q t).trans (same.trans (trace r s t).symm)
end LiteralMainTheorems.Bisectors
