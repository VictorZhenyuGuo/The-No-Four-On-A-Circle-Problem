import NoFourOnACircleV3_2_SortedLine
import NoFourOnACircleV3_2_GeometricChecks

/-! Exact geometric links between the canonical shell enumeration and the
finite obstruction family used by the actual random experiment. -/
namespace NoFourCircle.CollinearBridge
open SquareDeletion ThirdLayer.TwoAxisRoots FirstDirections FirstLineGraph FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Coordinate inequalities and membership in the actual finite grid agree. -/
theorem inside_grid {n : ℕ} {p : ThirdLayer.Site}
    (hp : CollinearEnumeration.inside n p) : p ∈ grid n := by
  obtain ⟨px0, pxn, py0, pyn⟩ := hp
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨p.1.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · exact Finset.mem_image.mpr ⟨p.2.toNat, Finset.mem_range.mpr (by omega), by omega⟩

theorem inside_board {n : ℕ} {p : ThirdLayer.Site}
    (hp : CollinearEnumeration.inside n p) : point p ∈ JointPattern.Grid.board n := by
  apply List.mem_toFinset.mpr
  rw [squarePoints, mem_rectanglePoints_iff]
  exact hp

theorem inShell_compatible {n r h : ℕ} {z : CollinearEnumeration.Quad}
    (rh : r < h) (shell : CollinearEnumeration.InShell n h z) :
    JointPattern.Grid.compatible n (SecondGeometry.directions r) ((colKey z).image point) := by
  obtain ⟨pg, qg, rg, sg, pq, qr, rs, aq, ar, hh⟩ := shell
  let d := CollinearEnumeration.reducedDirection z.p z.s
  let g : ℤ := Int.gcd (z.s.1-z.p.1) (z.s.2-z.p.2)
  obtain ⟨dx, dg, gx, gy, gp, dh⟩ := normal_data z.p z.s (inside_grid pg) (inside_grid sg) (by omega)
  change 0 < d.1 at dx
  change Int.gcd d.1 d.2 = 1 at dg
  change g*d.1 = z.s.1-z.p.1 at gx
  change g*d.2 = z.s.2-z.p.2 at gy
  change 0 < g at gp
  change height d ≤ n at dh
  have ht : height d = h := hh
  have alld (u : ThirdLayer.Site) (hu : u ∈ colKey z) :
      d.1*(u.2-z.p.2) = d.2*(u.1-z.p.1) := by
    have au : CollinearEnumeration.aligned z.p z.s u := by
      simp only [colKey, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · unfold CollinearEnumeration.aligned; ring
      · exact aq
      · exact ar
      · unfold CollinearEnumeration.aligned; ring
    have az : g*(d.1*(u.2-z.p.2)-d.2*(u.1-z.p.1)) = 0 := by
      dsimp only [CollinearEnumeration.aligned] at au
      calc
        _ = (g*d.1)*(u.2-z.p.2)-(g*d.2)*(u.1-z.p.1) := by ring
        _ = 0 := by rw [gx, gy]; exact au
    exact sub_eq_zero.mp ((mul_eq_zero.mp az).resolve_left gp.ne')
  have dm : d ∈ FirstDirections.heavy (max r n) := Finset.mem_filter.mpr
    ⟨(mem_box _ _).mpr (dh.trans (le_max_right ..)), Or.inl dx, dg⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, eq⟩ := (Finset.mem_image (f := point) (s := colKey z)).mp hu
    rw [←eq]
    simp only [colKey, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> apply inside_board <;> assumption
  · intro u hu v hv uv bad
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, e, he, par⟩ := bad
    have he' : e ∈ (FirstDirections.heavy r).toList.map point := List.mem_toFinset.mp he
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp he'
    subst e
    have fm : f ∈ FirstDirections.heavy r := Finset.mem_toList.mp hf
    have fm' : f ∈ FirstDirections.heavy (max r n) := by
      obtain ⟨fb, ff, fg⟩ := Finset.mem_filter.mp fm
      exact Finset.mem_filter.mpr ⟨(mem_box _ _).mpr (((mem_box _ _).mp fb).trans (le_max_left ..)), ff, fg⟩
    have ne : d ≠ f := by
      intro fq
      have fh := (mem_box _ _).mp (Finset.mem_filter.mp fm).1
      rw [←fq, ht] at fh
      omega
    have aa := alld a ha
    have ab := alld b hb
    have ax : b.1-a.1 ≠ 0 := by
      intro fq
      have xeq : a.1 = b.1 := by omega
      rw [xeq] at aa
      have ydiff := mul_left_cancel₀ dx.ne' (aa.trans ab.symm)
      apply uv
      apply congrArg point
      exact Prod.ext xeq (by omega)
    have db : d.1*(b.2-a.2) = d.2*(b.1-a.1) := by linear_combination ab-aa
    change f.1*(b.2-a.2) = f.2*(b.1-a.1) at par
    have zero : (d.1*f.2-d.2*f.1)*(b.1-a.1) = 0 := by
      linear_combination f.1*db-d.1*par
    exact nonparallel dm fm' ne (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right ax))

/-- Every light four-set is compatible with every heavy direction of the
actual two-layer sampler. -/
theorem lightLines_compatible {n r : ℕ} {Z : Finset ThirdLayer.Site}
    (hz : Z ∈ lightLines n r) :
    JointPattern.Grid.compatible n (SecondGeometry.directions r) (Z.image point) := by
  obtain ⟨_, z, eq, h, rh, _, shell⟩ := Finset.mem_filter.mp hz
  rw [←eq]
  exact inShell_compatible rh shell

/-- The canonical tuples are strictly ordered in the first coordinate. -/
theorem sites_sorted {n h : ℕ} {z : CollinearEnumeration.Quad}
    (shell : CollinearEnumeration.InShell n h z) :
    (LightIncidence.sites z).Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨_, _, _, _, pq, qr, rs, _, _, _⟩ := shell
  simp [LightIncidence.sites, List.pairwise_cons]
  omega

theorem sites_nodup {n h : ℕ} {z : CollinearEnumeration.Quad}
    (shell : CollinearEnumeration.InShell n h z) : (LightIncidence.sites z).Nodup := by
  apply (sites_sorted shell).imp
  intro a b h eq
  rw [eq] at h
  exact lt_irrefl _ h

theorem key_eq_sites (z : CollinearEnumeration.Quad) :
    colKey z = (LightIncidence.sites z).toFinset := by
  simp [colKey, LightIncidence.sites]

/-- Passing to unordered sets loses no information because tuples are sorted. -/
theorem colKey_injective {n m h k : ℕ} {z w : CollinearEnumeration.Quad}
    (hz : CollinearEnumeration.InShell n h z) (hw : CollinearEnumeration.InShell m k w)
    (eq : colKey z = colKey w) : z = w := by
  have perm := List.perm_of_nodup_nodup_toFinset_eq (sites_nodup hz) (sites_nodup hw)
    ((key_eq_sites z).symm.trans (eq.trans (key_eq_sites w)))
  have same := List.Perm.eq_of_pairwise (fun a b _ _ ab ba => (lt_asymm ab ba).elim)
    (sites_sorted hz) (sites_sorted hw) perm
  cases z
  cases w
  simpa only [LightIncidence.sites, List.cons.injEq, and_true,
    CollinearEnumeration.Quad.mk.injEq] using same

theorem inShell_boardFours {n h : ℕ} {z : CollinearEnumeration.Quad}
    (shell : CollinearEnumeration.InShell n h z) : colKey z ∈ boardFours n := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro p hp
    obtain ⟨pg, qg, rg, sg, _⟩ := shell
    simp only [colKey, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> apply inside_grid <;> assumption
  · rw [key_eq_sites, List.toFinset_card_of_nodup (sites_nodup shell)]
    rfl

/-- All canonical light tuples, with each primitive height included once. -/
def shellList (n r : ℕ) : ℕ → List CollinearEnumeration.Quad
  | 0 => []
  | j+1 => shellList n r j ++ CollinearEnumeration.enumeration n (r+j+1)

theorem shellList_length (n r j : ℕ) :
    (shellList n r j).length = TotientTail.lightCount n r j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [shellList, List.length_append, TotientTail.lightCount, ih]

theorem mem_shellList {n r j : ℕ} (hr : 1 ≤ r) (z : CollinearEnumeration.Quad) :
    z ∈ shellList n r j ↔ ∃ h, r < h ∧ h ≤ r+j ∧ CollinearEnumeration.InShell n h z := by
  induction j with
  | zero => simp only [shellList, List.not_mem_nil, false_iff]; rintro ⟨h, rh, hj, _⟩; omega
  | succ j ih =>
    rw [shellList, List.mem_append, ih, CollinearEnumeration.mem_enumeration_iff (by omega)]
    constructor
    · rintro (⟨h, rh, hj, hh⟩ | hh)
      · exact ⟨h, rh, by omega, hh⟩
      · exact ⟨r+j+1, by omega, by omega, hh⟩
    · rintro ⟨h, rh, hj, hh⟩
      by_cases he : h = r+j+1
      · right; simpa [he] using hh
      · left; exact ⟨h, rh, by omega, hh⟩

theorem shellList_nodup {n r : ℕ} (hr : 1 ≤ r) (j : ℕ) : (shellList n r j).Nodup := by
  induction j with
  | zero => simp [shellList]
  | succ j ih =>
    apply List.pairwise_append.mpr
    refine ⟨ih, CollinearEnumeration.enumeration_nodup .., ?_⟩
    intro a ha b hb eq
    obtain ⟨h, _, hj, hh⟩ := (mem_shellList hr a).mp ha
    have hb' := (CollinearEnumeration.mem_enumeration_iff (by omega : 2 ≤ r+j+1) b).mp hb
    have H := hh.2.2.2.2.2.2.2.2.2
    have K := hb'.2.2.2.2.2.2.2.2.2
    rw [eq] at H
    omega

/-- Exact equality between the actual finite obstruction family and the
canonical geometric enumeration used to establish the constant 7/(10π²). -/
theorem lightLines_eq_image {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    lightLines n r = ((shellList n r (n-r)).toFinset.image colKey) := by
  ext Z
  constructor
  · intro hz
    obtain ⟨_, z, eq, h, rh, hn, hs⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_image.mpr
    refine ⟨z, List.mem_toFinset.mpr ((mem_shellList hr z).mpr ⟨h, rh, ?_, hs⟩), eq⟩
    omega
  · intro hz
    obtain ⟨z, hmem, eq⟩ := (Finset.mem_image (f := colKey) (s := (shellList n r (n-r)).toFinset)).mp hz
    obtain ⟨h, rh, hn, hs⟩ := (mem_shellList hr z).mp (List.mem_toFinset.mp hmem)
    rw [←eq]
    exact Finset.mem_filter.mpr ⟨inShell_boardFours hs, z, rfl, h, rh, by omega, hs⟩

theorem lightLines_card {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    (lightLines n r).card = TotientTail.lightCount n r (n-r) := by
  rw [lightLines_eq_image hr rn, Finset.card_image_of_injOn, List.toFinset_card_of_nodup
    (shellList_nodup hr _), shellList_length]
  intro z hz w hw eq
  obtain ⟨h, _, _, hs⟩ := (mem_shellList hr z).mp (List.mem_toFinset.mp hz)
  obtain ⟨k, _, _, ks⟩ := (mem_shellList hr w).mp (List.mem_toFinset.mp hw)
  exact colKey_injective hs ks eq

end
end NoFourCircle.CollinearBridge
