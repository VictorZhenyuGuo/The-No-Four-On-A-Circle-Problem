import NoFourOnACircleV3_3_HostKernel

/-! # Actual geometric order on perforated special lines

The positions are original lattice coordinates, while the kernel arguments
are ranks after filtering the host.  Reflection equations remain equations
in the positions.  Their rank differences are separated by at least two.
-/
namespace NoFourCircle.HostRanks
open RootTestGeometry JointPattern.Grid SpecialRanks HostKernel
noncomputable section

/-- The surviving x coordinates (rows) or y coordinates (other special
directions) remain strictly ordered, regardless of the deleted sites. -/
theorem major_sorted (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) :
    ((line n host (dir e) base).map (fun p => (major e p).toNat)).Pairwise (· < ·) := by
  have sub : ((line n host (dir e) base).map (fun p => (major e p).toNat)).Sublist
      ((lineSites n (dir e) base).map (fun p => (major e p).toNat)) :=
    List.Sublist.map _ List.filter_sublist
  have full : ((lineSites n (dir e) base).map (fun p => (major e p).toNat)).Pairwise (· < ·) := by
    rw [key_interval n e base board]
    exact List.pairwise_lt_range'
  exact full.sublist sub

/-- A total coordinate function for the rank search.  Only indices below
the actual host-line length enter any reflection query. -/
def position (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint) (i : ℕ) : ℤ :=
  if hi : i < (line n host (dir e) base).length then
    major e ((line n host (dir e) base)[i]) else 0

theorem position_order (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) :
    ∀ i j, i < (line n host (dir e) base).length → j < (line n host (dir e) base).length →
      i < j → position n host e base i < position n host e base j := by
  intro i j hi hj hij
  have h := List.pairwise_iff_getElem.mp (major_sorted n host e base board)
    i j (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map] at h
  simp only [position, dif_pos hi, dif_pos hj]
  omega

theorem position_at_site {n : ℕ} {host : Finset GridPoint} {e : Key} {base p : GridPoint}
    (hp : p ∈ line n host (dir e) base) :
    position n host e base ((line n host (dir e) base).idxOf p) = major e p := by
  have hi := List.idxOf_lt_length_of_mem hp
  simp only [position, dif_pos hi, List.getElem_idxOf]

/-- The complete rank representation of one geometric reflection slice. -/
def fiber (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) (s : ℤ) : MaskProjection.Fiber :=
  MaskProjection.rankedFiber (line n host (dir e) base).length
    (position n host e base) (position_order n host e base board) s

/-- Every permitted pair satisfying the original coordinate reflection
equation is found at exactly the partner's new rank. -/
theorem geometric_partner {n : ℕ} {host : Finset GridPoint} {e : Key} {base p q : GridPoint}
    (board : base ∈ squarePoints n) (hp : p ∈ line n host (dir e) base)
    (hq : q ∈ line n host (dir e) base) {s : ℤ} (axis : major e p + major e q = s) :
    MaskProjection.partner (line n host (dir e) base).length (position n host e base) s
      ((line n host (dir e) base).idxOf p) = some ((line n host (dir e) base).idxOf q) := by
  apply MaskProjection.all_partners _ _ (position_order n host e base board)
    (List.idxOf_lt_length_of_mem hq)
  simpa only [position_at_site hp, position_at_site hq] using axis

/-- A host line's cyclic-kernel mass on a geometric reflection slice is
bounded independently of the spacing of its lattice sites. -/
theorem fiber_bound (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) (s : ℤ) (H : ℚ) (hh : 2 ≤ H) :
    MaskProjection.contribution (fiber n host e base board s) H ≤
      ((line n host (dir e) base).length : ℚ) + 2 * H :=
  MaskProjection.fiber_bound _ H hh

/-- All actual rank offsets of the geometric reflection slice are
2-separated.  This is the input for both unwrapped-kernel half-mass bounds. -/
theorem offsets_separated (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) (s : ℤ) :
    (fiber n host e base board s).offsets.Pairwise (fun x y => x + 2 ≤ y) :=
  (fiber n host e base board s).spaced

end
end NoFourCircle.HostRanks
