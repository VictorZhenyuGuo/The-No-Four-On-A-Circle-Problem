import NoFourOnACircleV3_3_ConcentrationStrata
import NoFourOnACircleV3_3_CollinearBridge
import NoFourOnACircleV3_2_SpecialBase

/-! Geometric pair counts for the finite four-set family on the actual sample
space, with ordered-pair multiplicities retained throughout. -/
namespace NoFourCircle.CollinearPairs
open CollinearBridge CollinearEnumeration SquareDeletion FirstSource
open DeletionConcentration
noncomputable section
attribute [local instance] Classical.propDecidable

def key (z : Quad) : Finset GridPoint := (colKey z).image point

def family (n r : ℕ) : Finset (Finset GridPoint) :=
  (lightLines n r).image (fun Z => Z.image point)

def tuples (n r : ℕ) : Finset Quad := (shellList n r (n-r)).toFinset

theorem tuples_light {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) {z : Quad}
    (hz : z ∈ tuples n r) : LightIncidence.Light n r z := by
  obtain ⟨h, rh, hn, hs⟩ := (mem_shellList hr z).mp (List.mem_toFinset.mp hz)
  exact ⟨h, rh, by omega, hs⟩

theorem family_eq {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    family n r = (tuples n r).image key := by
  rw [family, lightLines_eq_image hr rn, Finset.image_image]
  rfl

theorem key_mem (z : Quad) (p : Site) : point p ∈ key z ↔ p ∈ LightIncidence.sites z := by
  rw [key, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, eq⟩
    have same := point_inj eq
    rw [same, key_eq_sites] at hu
    exact List.mem_toFinset.mp hu
  · intro hp
    exact ⟨p, by rw [key_eq_sites]; exact List.mem_toFinset.mpr hp, rfl⟩

theorem key_inj {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) : Set.InjOn key (tuples n r) := by
  intro z hz w hw eq
  obtain ⟨h, _, _, hs⟩ := tuples_light hr rn hz
  obtain ⟨k, _, _, ks⟩ := tuples_light hr rn hw
  apply colKey_injective hs ks
  exact (Finset.image_inj point_inj).mp eq

theorem family_card {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    (family n r).card = TotientTail.lightCount n r (n-r) := by
  rw [family_eq hr rn, Finset.card_image_of_injOn (key_inj hr rn), tuples,
    List.toFinset_card_of_nodup (shellList_nodup hr _), shellList_length]

theorem family_four {n r : ℕ} {V : Finset GridPoint} (hv : V ∈ family n r) : V.card = 4 := by
  obtain ⟨Z, hz, eq⟩ := (Finset.mem_image (f := fun Z => Z.image point) (s := lightLines n r)).mp hv
  rw [←eq, Finset.card_image_of_injective _ point_inj]
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz).1).2

theorem family_compatible {n r : ℕ} {V : Finset GridPoint} (hv : V ∈ family n r) :
    JointPattern.Grid.compatible n (SecondGeometry.directions r) V := by
  obtain ⟨Z, hz, eq⟩ := (Finset.mem_image (f := fun Z => Z.image point) (s := lightLines n r)).mp hv
  rw [←eq]
  exact lightLines_compatible hz

def pairKey (p : Quad × Quad) := (key p.1, key p.2)

def liftPairs (n r : ℕ) (P : Finset (Finset GridPoint × Finset GridPoint)) : Finset (Quad × Quad) :=
  ((tuples n r) ×ˢ (tuples n r)).filter (fun p => pairKey p ∈ P)

theorem liftPairs_card {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    (P : Finset (Finset GridPoint × Finset GridPoint)) (sub : P ⊆ (family n r) ×ˢ (family n r)) :
    (liftPairs n r P).card = P.card := by
  have inj : Set.InjOn pairKey (liftPairs n r P) := by
    intro p hp q hq eq
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (key_inj hr rn hp'.1 hq'.1 (congrArg Prod.fst eq))
      (key_inj hr rn hp'.2 hq'.2 (congrArg Prod.snd eq))
  have img : (liftPairs n r P).image pairKey = P := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hp
      exact eq ▸ (Finset.mem_filter.mp hq).2
    · intro hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (sub hp)
      rw [family_eq hr rn] at h1 h2
      obtain ⟨z, hz, eqz⟩ := Finset.mem_image.mp h1
      obtain ⟨w, hw, eqw⟩ := Finset.mem_image.mp h2
      have eq : pairKey (z,w) = p := Prod.ext eqz eqw
      exact Finset.mem_image.mpr ⟨(z,w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz, hw⟩, eq ▸ hp⟩, eq⟩
  rw [←Finset.card_image_of_injOn inj, img]

theorem liftPairs_spec {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    {P : Finset (Finset GridPoint × Finset GridPoint)} {p : Quad × Quad}
    (hp : p ∈ liftPairs n r P) :
    LightIncidence.Light n r p.1 ∧ LightIncidence.Light n r p.2 ∧ pairKey p ∈ P := by
  obtain ⟨hp, mem⟩ := Finset.mem_filter.mp hp
  obtain ⟨left, right⟩ := Finset.mem_product.mp hp
  exact ⟨tuples_light hr rn left, tuples_light hr rn right, mem⟩

theorem common_site {p q : Quad} (overlap : ¬Disjoint (key p) (key q)) :
    ∃ x, x ∈ LightIncidence.sites p ∧ x ∈ LightIncidence.sites q := by
  obtain ⟨u, up, uq⟩ := Finset.not_disjoint_iff.mp overlap
  obtain ⟨x, _, eq⟩ := (Finset.mem_image (f := point) (s := colKey p)).mp up
  rw [←eq] at up uq
  exact ⟨x, (key_mem p x).mp up, (key_mem q x).mp uq⟩

/-- Actual ordered intersecting four-set pairs, with the core's explicit constant. -/
theorem intersecting_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    (P : Finset (Finset GridPoint × Finset GridPoint))
    (sub : P ⊆ (family n r) ×ˢ (family n r))
    (hit : ∀p∈P, ¬Disjoint p.1 p.2) : r^2*P.card ≤ 256*n^8 := by
  rw [←liftPairs_card hr rn P sub, ←Finset.length_toList]
  apply LightIncidence.intersecting_pair_count (by omega) _ (Finset.nodup_toList _)
  intro p hp
  obtain ⟨left, right, mem⟩ := liftPairs_spec hr rn (Finset.mem_toList.mp hp)
  exact ⟨left, right, common_site (hit _ mem)⟩

theorem family_noSpecial {n r : ℕ} (hr : 1 ≤ r) {V : Finset GridPoint}
    (hv : V ∈ family n r) : noSpecial V := by
  have good := family_compatible hv
  intro p hp q hq ne e par
  apply good.2 p hp q hq ne
  exact ⟨good.1 hp, JointPattern.Grid.dir e,
    List.mem_toFinset.mpr (FirstSource.dirs_special hr e), par⟩

theorem key_family {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) {z : Quad}
    (hz : z ∈ tuples n r) : key z ∈ family n r := by
  rw [family_eq hr rn]
  exact Finset.mem_image_of_mem _ hz

theorem tuples_card {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) :
    (tuples n r).card = (family n r).card := by
  rw [family_eq hr rn, Finset.card_image_of_injOn (key_inj hr rn)]

theorem key_exists {z : Quad} {p : GridPoint} (hp : p ∈ key z) :
    ∃ x ∈ LightIncidence.sites z, point x = p := by
  obtain ⟨x, hx, eq⟩ := (Finset.mem_image (f := point) (s := colKey z)).mp hp
  rw [key_eq_sites] at hx
  exact ⟨x, List.mem_toFinset.mp hx, eq⟩

theorem special_of_parallel (e : JointPattern.Grid.Dir) (p q : Site)
    (par : RootTestGeometry.parallel (JointPattern.Grid.dir e) (point p) (point q)) :
    LightIncidence.special p q := by
  cases e <;> simp only [RootTestGeometry.parallel, JointPattern.Grid.dir, point] at par
  all_goals unfold LightIncidence.special; omega

theorem parallel_of_special {p q : Site} (sp : LightIncidence.special p q) :
    ∃ e : JointPattern.Grid.Dir, RootTestGeometry.parallel (JointPattern.Grid.dir e) (point p) (point q) := by
  rcases sp with h | h | h | h
  · exact ⟨.column, by simp [RootTestGeometry.parallel, JointPattern.Grid.dir, point]; omega⟩
  · exact ⟨.row, by simp [RootTestGeometry.parallel, JointPattern.Grid.dir, point]; omega⟩
  · exact ⟨.rising, by simp [RootTestGeometry.parallel, JointPattern.Grid.dir, point]; omega⟩
  · exact ⟨.falling, by simp [RootTestGeometry.parallel, JointPattern.Grid.dir, point]; omega⟩

/-- Any special chord of the union must run between the two individually
special-free four-sets. -/
theorem cross_chord {A B : Finset GridPoint} (ha : noSpecial A) (hb : noSpecial B)
    (bad : ¬noSpecial (A ∪ B)) :
    ∃ p ∈ A, ∃ q ∈ B, p ≠ q ∧ ∃e : JointPattern.Grid.Dir,
      RootTestGeometry.parallel (JointPattern.Grid.dir e) p q := by
  by_contra! no
  apply bad
  intro p hp q hq ne e par
  rcases Finset.mem_union.mp hp with pa | pb <;> rcases Finset.mem_union.mp hq with qa | qb
  · exact ha p pa q qa ne e par
  · exact no p pa q qb ne e par
  · apply no q qa p pb ne.symm e
    unfold RootTestGeometry.parallel at par ⊢
    linear_combination -par
  · exact hb p pb q qb ne e par

theorem cross_sites {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) {p q : Quad}
    (hp : p ∈ tuples n r) (hq : q ∈ tuples n r)
    (bad : ¬noSpecial (key p ∪ key q)) :
    ∃x∈LightIncidence.sites p, ∃y∈LightIncidence.sites q, x ≠ y ∧ LightIncidence.special x y := by
  obtain ⟨a, ha, b, hb, ne, e, par⟩ := cross_chord
    (family_noSpecial hr (key_family hr rn hp)) (family_noSpecial hr (key_family hr rn hq)) bad
  obtain ⟨x, hx, eqx⟩ := key_exists ha
  obtain ⟨y, hy, eqy⟩ := key_exists hb
  rw [←eqx, ←eqy] at ne par
  exact ⟨x, hx, y, hy, fun eq => ne (congrArg point eq), special_of_parallel e x y par⟩

/-- Exceptional pairs, including the disjoint class, obey the explicit
O(|Q| n⁴/r) geometric estimate. -/
theorem special_cross_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    (P : Finset (Finset GridPoint × Finset GridPoint))
    (sub : P ⊆ (family n r) ×ˢ (family n r))
    (bad : ∀p∈P, ¬noSpecial (p.1 ∪ p.2)) :
    r*P.card ≤ 256*(family n r).card*n^4 := by
  have core := LightIncidence.special_cross_pair_count (n := n) (R := r) (by omega)
    (tuples n r).toList (liftPairs n r P).toList (Finset.nodup_toList _) (by
      intro p hp
      have mem := Finset.mem_toList.mp hp
      have inc := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
      obtain ⟨_, right, pmem⟩ := liftPairs_spec hr rn mem
      obtain ⟨x, hx, y, hy, _, sp⟩ := cross_sites hr rn inc.1 inc.2 (bad _ pmem)
      exact ⟨Finset.mem_toList.mpr inc.1, right, x, hx, y, hy, sp⟩)
  simpa only [Finset.length_toList, liftPairs_card hr rn P sub, tuples_card hr rn] using core

/-- The sharper exceptional estimate for intersecting four-sets. -/
theorem overlap_special_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    (P : Finset (Finset GridPoint × Finset GridPoint))
    (sub : P ⊆ (family n r) ×ˢ (family n r))
    (hit : ∀p∈P, ¬Disjoint p.1 p.2)
    (bad : ∀p∈P, ¬noSpecial (p.1 ∪ p.2)) :
    P.card ≤ 262144*(family n r).card*n^2*(n.log2+1) := by
  have core := LightIncidence.one_overlap_special_pair_count (n := n) (R := r) (by omega)
    (tuples n r).toList (liftPairs n r P).toList (Finset.nodup_toList _) (by
      intro p hp
      have mem := Finset.mem_toList.mp hp
      have inc := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
      obtain ⟨_, right, pmem⟩ := liftPairs_spec hr rn mem
      obtain ⟨v, vl, vr⟩ := common_site (hit _ pmem)
      obtain ⟨x, hx, y, hy, ne, sp⟩ := cross_sites hr rn inc.1 inc.2 (bad _ pmem)
      have yv : y ≠ v := by
        intro eq
        obtain ⟨e, par⟩ := parallel_of_special sp
        apply family_noSpecial hr (key_family hr rn inc.1)
          (point x) ((key_mem _ _).mpr hx) (point y)
          ((key_mem _ _).mpr (eq ▸ vl)) (fun e => ne (point_inj e)) e par
      exact ⟨Finset.mem_toList.mpr inc.1, right, v, vl, vr, x, hx, y, hy, yv, sp⟩)
  simpa only [Finset.length_toList, liftPairs_card hr rn P sub, tuples_card hr rn] using core

theorem common_two {p q : Quad} (overlap : 2 ≤ (key p ∩ key q).card) :
    ∃x∈LightIncidence.sites p, x∈LightIncidence.sites q ∧
      ∃y∈LightIncidence.sites p, y∈LightIncidence.sites q ∧ x≠y := by
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (key p ∩ key q).card)
  obtain ⟨ap, aq⟩ := Finset.mem_inter.mp ha
  obtain ⟨bp, bq⟩ := Finset.mem_inter.mp hb
  obtain ⟨x, hx, eqx⟩ := key_exists ap
  obtain ⟨y, hy, eqy⟩ := key_exists bp
  rw [←eqx] at aq
  rw [←eqy] at bq
  exact ⟨x, hx, (key_mem q x).mp aq, y, hy, (key_mem q y).mp bq,
    fun eq => ne (eqx.symm.trans ((congrArg point eq).trans eqy))⟩

theorem outside_card {n h : ℕ} {p q : Quad} (hq : InShell n h q) :
    LightIncidence.outsideCount p q = (key q \ key p).card := by
  have nd := (sites_nodup hq).filter (fun y => !(LightIncidence.sites p).contains y)
  have eq : ((LightIncidence.sites q).filter (fun y => !(LightIncidence.sites p).contains y)).toFinset =
      colKey q \ colKey p := by
    ext x
    simp [key_eq_sites]
  change ((LightIncidence.sites q).filter (fun y => !(LightIncidence.sites p).contains y)).length = _
  rw [←List.toFinset_card_of_nodup nd, eq]
  rw [key, key, ←Finset.image_sdiff _ _ point_inj, Finset.card_image_of_injective _ point_inj]

/-- The finite multiplicity-preserving estimate for unions of five or six sites. -/
theorem multioverlap_bound {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n) (t : ℕ) (ts : t ≤ 2)
    (P : Finset (Finset GridPoint × Finset GridPoint))
    (sub : P ⊆ (family n r) ×ˢ (family n r))
    (size : ∀p∈P, (p.1 ∪ p.2).card = 4+t) :
    r^(t+1)*P.card ≤ 16*2^t*(4+t)^4*n^(5+t) := by
  have core := LightIncidence.multioverlap_pair_count (n := n) (R := r) (by omega) t
    (liftPairs n r P).toList (Finset.nodup_toList _) (by
      intro p hp
      have mem := Finset.mem_toList.mp hp
      obtain ⟨left, right, pmem⟩ := liftPairs_spec hr rn mem
      have inc := Finset.mem_product.mp (sub pmem)
      have lc : (key p.1).card = 4 := family_four inc.1
      have rc : (key p.2).card = 4 := family_four inc.2
      have total := Finset.card_union_add_card_inter (key p.1) (key p.2)
      have union := size _ pmem
      change (key p.1 ∪ key p.2).card = 4+t at union
      rw [lc, rc, union] at total
      obtain ⟨h, rh, hn, sh⟩ := right
      have out : LightIncidence.outsideCount p.1 p.2 = t := by
        rw [outside_card sh, Finset.card_sdiff, rc]
        omega
      exact ⟨left, ⟨h, rh, hn, sh⟩, out, common_two (by omega)⟩)
  simpa only [Finset.length_toList, liftPairs_card hr rn P sub] using core

/-- A whole finite set on the line of a light tuple has no special chord. -/
theorem shell_line_noSpecial {n r h : ℕ} (hr : 1 ≤ r) (rh : r < h) {z : Quad}
    (shell : InShell n h z) (U : Finset Site)
    (along : ∀u∈U, CollinearEnumeration.aligned z.p z.s u) : noSpecial (U.image point) := by
  obtain ⟨pg, _, _, sg, pq, qr, rs, _, _, hh⟩ := shell
  let d := reducedDirection z.p z.s
  let g : ℤ := Int.gcd (z.s.1-z.p.1) (z.s.2-z.p.2)
  obtain ⟨dx, dg, gx, gy, gp, _⟩ := normal_data z.p z.s (inside_grid pg) (inside_grid sg) (by omega)
  change 0 < d.1 at dx
  change Int.gcd d.1 d.2 = 1 at dg
  change g*d.1 = z.s.1-z.p.1 at gx
  change g*d.2 = z.s.2-z.p.2 at gy
  change 0 < g at gp
  have all (u) (hu : u∈U) : d.1*(u.2-z.p.2) = d.2*(u.1-z.p.1) := by
    have au := along u hu
    have az : g*(d.1*(u.2-z.p.2)-d.2*(u.1-z.p.1))=0 := by
      calc
        _ = (g*d.1)*(u.2-z.p.2)-(g*d.2)*(u.1-z.p.1) := by ring
        _ = 0 := by rw [gx, gy]; exact au
    exact sub_eq_zero.mp ((mul_eq_zero.mp az).resolve_left gp.ne')
  intro p hp q hq ne e par
  obtain ⟨a, ha, eqp⟩ := (Finset.mem_image (f:=point) (s:=U)).mp hp
  obtain ⟨b, hb, eqq⟩ := (Finset.mem_image (f:=point) (s:=U)).mp hq
  rw [←eqp, ←eqq] at ne par
  have aa := all a ha
  have ab := all b hb
  have ax : b.1-a.1 ≠ 0 := by
    intro eq
    have xeq : a.1=b.1 := by omega
    rw [xeq] at aa
    have yd := mul_left_cancel₀ dx.ne' (aa.trans ab.symm)
    exact ne (congrArg point (Prod.ext xeq (by omega)))
  have db : d.1*(b.2-a.2)=d.2*(b.1-a.1) := by linear_combination ab-aa
  change (JointPattern.Grid.dir e).x*(b.2-a.2)=(JointPattern.Grid.dir e).y*(b.1-a.1) at par
  have zero : (d.1*(JointPattern.Grid.dir e).y-d.2*(JointPattern.Grid.dir e).x)*(b.1-a.1)=0 := by
    linear_combination (JointPattern.Grid.dir e).x*db-d.1*par
  have de := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right ax)
  have de' : RootTestGeometry.parallel (JointPattern.Grid.dir e) (point (0,0)) (point d) := by
    change (JointPattern.Grid.dir e).x*(d.2-0)=(JointPattern.Grid.dir e).y*(d.1-0)
    nlinarith only [de]
  have small := primitive_special (crossingDir e) dg (by simpa only [sub_zero] using (cross_eq e (0,0) d).mp de')
  change LightTrapezoid.height d.1 d.2 = h at hh
  omega

theorem multioverlap_noSpecial {n r : ℕ} (hr : 1 ≤ r) (rn : r ≤ n)
    {A B : Finset GridPoint} (ha : A ∈ family n r) (hb : B ∈ family n r)
    (common : 2 ≤ (A ∩ B).card) : noSpecial (A ∪ B) := by
  rw [family_eq hr rn] at ha hb
  obtain ⟨p, hp, eqa⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, eqb⟩ := Finset.mem_image.mp hb
  rw [←eqa, ←eqb] at common ⊢
  obtain ⟨h, rh, _, sh⟩ := tuples_light hr rn hp
  have lightq := tuples_light hr rn hq
  have al := LightIncidence.multioverlap_aligned (by omega : 0<r) sh lightq (common_two common)
  change noSpecial ((colKey p).image point ∪ (colKey q).image point)
  rw [←Finset.image_union]
  apply shell_line_noSpecial hr rh sh
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · simp only [colKey, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · unfold CollinearEnumeration.aligned; ring
    · exact sh.2.2.2.2.2.2.2.1
    · exact sh.2.2.2.2.2.2.2.2.1
    · unfold CollinearEnumeration.aligned; ring
  · rw [key_eq_sites] at hx
    exact al x (List.mem_toFinset.mp hx)

end
end NoFourCircle.CollinearPairs
