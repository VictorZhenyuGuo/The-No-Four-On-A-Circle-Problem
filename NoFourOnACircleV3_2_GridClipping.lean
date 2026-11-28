import NoFourOnACircleV3_2_ClippedHistories

/-! # Resource clipping derived from the first matching law on the square grid -/
namespace NoFourCircle.OldHistoryClipping
open RootTestVariance RootTestGeometry AxisAssignments AxisAssignments.AllLine RowConditional

/-- Geometry of the free special factors for a test with a fixed resource. -/
structure FreeDirections (d : GridPoint) where
  factors : List GridPoint
  nonzero : d.x≠0 ∨ d.y≠0
  dim : factors.length≤4
  independent : factors.Pairwise nonparallel
  nz : ∀e∈factors, e.x≠0 ∨ e.y≠0
  transverse : ∀e∈factors,nonparallel d e

/-- The line record can be empty or contain its specified first-layer
mark. A bisector test can carry the kernel of its compulsory reflection. -/
inductive GridTest (H : ℚ)
  | line (base d : GridPoint) (frame : FreeDirections d) (mark : Option GridPoint)
  | axis (d : GridPoint) (c : ℤ) (frame : FreeDirections d) (own : RootPair→ℚ)
      (bounded : ∀r,0≤own r ∧ own r≤H)

def ownMark (n : ℕ) (H : ℚ) (d : GridPoint) (mark : Option GridPoint) (p : GridPoint) : ℚ :=
  match mark with
  | none => 1
  | some u => gridKernel n H p d u

def GridTest.value {H : ℚ} (test : GridTest H) (n : ℕ) (o : List GridPoint) : ℚ :=
  match test with
  | .line base d f mark => lineTest n base d f.factors (gridKernel n H) (ownMark n H d mark) o
  | .axis d c f own _ => axisTest n d c f.factors (fun r=>gridKernel n H r.1) own o

def GridTest.center {H : ℚ} (test : GridTest H) (n : ℕ) (heavy : List GridPoint) (μ : ℚ) : ℚ :=
  match test with
  | .line base d f mark => proxy
      (linePolynomial n base d f.factors (gridKernel n H) (ownMark n H d mark) (gridOK n heavy)) μ
  | .axis d c f own _ => proxy (axisPolynomial n d c f.factors (fun r=>gridKernel n H r.1)
      own (gridOK n heavy)) μ

def GridTest.cost {H : ℚ} (s : GridTest H) (n : ℕ) (dirs J : List GridPoint) (μ ε : ℚ) :=
  let A := (match s with | .line ..=>(64:ℚ) | .axis ..=>144)*H^5
  let P : ℚ := ((1+J.length)^5:ℕ)
  2*varianceCost n dirs.length ε (P*A)+
    2*((P+(neighborhood n dirs J).length*μ)*(6*A))^2

theorem GridTest.variance {H μ ε : ℚ} (test : GridTest H) (n : ℕ) (heavy J : List GridPoint)
    (L : FiniteLaw GridPoint) (cut : ℕ) (hn : 1≤n) (hh : 2<H) (hm : 0≤μ ∧ μ≤1)
    (eps : 0≤ε ∧ 2*ε≤1) (small : (n:ℚ)*μ≤1) (nz : ∀d∈heavy,d.x≠0 ∨ d.y≠0)
    (nd : J.Nodup) (length : J.length+10≤cut) (support : ∀o∈L.outcomes,gridOK n heavy o=true)
    (src : SourceLaw L (gridOK n heavy) μ ε cut) (pos : 0 < inclusion L J) :
    mean (conditionalLaw L J pos) (fun o=>(test.value n o-test.center n heavy μ)^2)≤test.cost n heavy J μ ε := by
  have hH : 1≤H := by linarith
  have cur : SourceLaw L (gridOK n heavy) μ ε (J.length+10) :=
    fun A hA ha=>src A hA (ha.trans length)
  have ok : gridOK n heavy J=true := by
    cases h : gridOK n heavy J with
    | true => rfl
    | false =>
      have z := src J nd (by omega)
      rw [h] at z
      exact False.elim (pos.ne' z)
  cases test with
  | line base d f mark =>
    apply weighted_line_conditional_variance n base d f.factors heavy J _ _ L hn hH hm eps small
      f.nonzero f.dim f.independent f.nz f.transverse (grid_kernel_bounds n hh) _ nz nd ok support pos cur
    intro p
    cases mark with
    | none => exact ⟨zero_le_one,hH⟩
    | some u => exact grid_kernel_bounds n hh p d u
  | axis d c f own bounded =>
    exact weighted_axis_conditional_variance n d c f.factors heavy J _ _ L hn hH hm eps small
      f.nonzero f.dim f.independent f.nz f.transverse (fun r=>grid_kernel_bounds n hh r.1) bounded nz nd ok support pos cur

/-- One resource family after revealing the prescribed first-layer set I.
The actual degree-five variance estimate is used under the joined event
for I and the partner. The common bound is independent of the number of
possible partners on the supporting line. -/
theorem grid_family {β : Type} (js : List β) (pins : β→List GridPoint) {H μ ε : ℚ}
    (tests : β→GridTest H) (n : ℕ) (heavy I : List GridPoint)
    (L : FiniteLaw GridPoint) (cut : ℕ) (hn : 1≤n) (hh : 2<H) (hm : 0≤μ ∧ μ≤1)
    (eps : 0≤ε ∧ 2*ε≤1) (small : (n:ℚ)*μ≤1) (nz : ∀d∈heavy,d.x≠0 ∨ d.y≠0)
    (support : ∀o∈L.outcomes,gridOK n heavy o=true) (src : SourceLaw L (gridOK n heavy) μ ε cut)
    (pos : 0 < inclusion L I) (nd : ∀j∈js,(joinSupports I (pins j)).Nodup)
    (length : ∀j∈js,(joinSupports I (pins j)).length+10≤cut)
    (exclusive : ∀o∈(conditionalLaw L I pos).outcomes,sumF js (fun j=>occurs (pins j) o)≤1)
    (gap V : ℚ) (gp : 0<gap) (vp : 0≤V)
    (budget : ∀j∈js,(tests j).cost n heavy (joinSupports I (pins j)) μ ε≤V) :
    mean (conditionalLaw L I pos) (fun o=>if js.any (fun j=>held (pins j) o &&
      decide ((tests j).center n heavy μ+gap≤(tests j).value n o)) then 1 else 0)≤V/gap^2 := by
  apply family_clipping (conditionalLaw L I pos) js pins (fun j=>(tests j).value n)
    (fun j=>(tests j).center n heavy μ) gap V gp vp exclusive
  intro j hj prior
  rw [nested_mean L I (pins j) pos prior]
  exact ((tests j).variance n heavy _ L cut hn hh hm eps small nz (nd j hj) (length j hj)
    support src (joint_prior L I (pins j) pos prior)).trans (budget j hj)

/-- A heavy line in a first matching supplies at most one compulsory
old partner, irrespective of its number of possible grid locations. -/
theorem heavy_partners_exclusive (n : ℕ) (heavy : List GridPoint) (d p : GridPoint)
    (hd : d∈heavy) (old : List GridPoint) (ok : gridOK n heavy old=true) :
    sumF (lineSites n d p) (fun u=>occurs [u] old)≤1 := by
  let sites := lineSites n d p
  let marked := sites.filter (fun u=>decide (u∈old))
  have id (xs : List GridPoint) : sumF xs (fun u=>occurs [u] old)=
      ((xs.filter (fun u=>decide (u∈old))).length:ℚ) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x∈old <;> simp [sumF,occurs,h] at ih ⊢ <;> linarith
  have unique (u v : GridPoint) (hu : u∈marked) (hv : v∈marked) : u=v := by
    obtain ⟨uu,uo⟩ := List.mem_filter.mp hu
    obtain ⟨vv,vo⟩ := List.mem_filter.mp hv
    have pu : parallel d p u := of_decide_eq_true (List.mem_filter.mp uu).2
    have pv : parallel d p v := of_decide_eq_true (List.mem_filter.mp vv).2
    by_contra ne
    have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 u
      (of_decide_eq_true uo)) v (of_decide_eq_true vo)
    simp [ne] at h
    have neg := h d hd
    apply neg
    unfold parallel at *
    linarith
  by_cases empty : marked=[]
  · rw [id]; change (marked.length:ℚ)≤1
    simp [empty]
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ empty
    have nd : marked.Nodup :=
      ((gridRows_nodup n 0 n).sublist List.filter_sublist).sublist List.filter_sublist
    have cp : marked.Subperm [v] := nd.subperm (by intro u hu;simp [unique u v hu hv])
    rw [id]
    exact_mod_cast cp.length_le

/-- An unconditioned empty-record test contributes one family. For an
occupied record or a bisector the member is indexed by its old partner
on a fixed heavy line. -/
inductive Resources (n : ℕ) (heavy : List GridPoint) (H : ℚ)
  | fixed (test : GridTest H)
  | partners (root direction : GridPoint) (heavyDirection : direction∈heavy)
      (test : GridPoint→GridTest H)

def Resources.probes {n heavy H} : Resources n heavy H → List (List GridPoint × GridTest H)
  | .fixed test => [([],test)]
  | .partners root d _ test => (lineSites n d root).map (fun u=>([u],test u))

def Resources.trips {n heavy H} (r : Resources n heavy H) (μ gap : ℚ) (o : List GridPoint) : Bool :=
  r.probes.any (fun j=>held j.1 o && decide (j.2.center n heavy μ+gap≤j.2.value n o))

theorem Resources.exclusive {n heavy H} (r : Resources n heavy H) (o : List GridPoint) (ok : gridOK n heavy o=true) :
    sumF r.probes (fun j=>occurs j.1 o)≤1 := by
  cases r with
  | fixed t => simp [Resources.probes,sumF,occurs]
  | partners root d hd test =>
    simpa [Resources.probes,sumF,List.map_map,Function.comp_def] using heavy_partners_exclusive n heavy d root hd o ok

private theorem two_events (a b : Bool) : (if a || b then (1:ℚ) else 0)≤(if a then 1 else 0)+(if b then 1 else 0) := by
  cases a <;> cases b <;> norm_num

/-- The total probability of clipping in a prescribed set of incident
resource families, conditional on the first-layer pins. All grid tests
share a common variance budget and gap. -/
theorem many_resources {H μ ε : ℚ} (n : ℕ) (heavy I : List GridPoint)
    (families : List (Resources n heavy H)) (L : FiniteLaw GridPoint) (cut : ℕ)
    (hn : 1≤n) (hh : 2<H) (hm : 0≤μ ∧ μ≤1) (eps : 0≤ε ∧ 2*ε≤1) (small : (n:ℚ)*μ≤1)
    (nz : ∀d∈heavy,d.x≠0 ∨ d.y≠0) (support : ∀o∈L.outcomes,gridOK n heavy o=true)
    (src : SourceLaw L (gridOK n heavy) μ ε cut) (pos : 0 < inclusion L I)
    (nd : ∀r∈families,∀q∈r.probes,(joinSupports I q.1).Nodup)
    (length : ∀r∈families,∀q∈r.probes,(joinSupports I q.1).length+10≤cut)
    (gap V : ℚ) (gp : 0<gap) (vp : 0≤V)
    (budget : ∀r∈families,∀q∈r.probes,q.2.cost n heavy (joinSupports I q.1) μ ε≤V) :
    mean (conditionalLaw L I pos) (fun o=>if families.any (fun r=>r.trips μ gap o) then 1 else 0)
      ≤(families.length:ℚ)*(V/gap^2) := by
  let M := conditionalLaw L I pos
  have each (r) (mem : r∈families) : mean M (fun o=>if r.trips μ gap o then 1 else 0)≤V/gap^2 := by
    apply grid_family r.probes Prod.fst Prod.snd n heavy I L cut hn hh hm eps small nz support src pos
      (nd r mem) (length r mem) _ gap V gp vp (budget r mem)
    intro o ho
    exact r.exclusive o (support o (List.mem_filter.mp ho).1)
  clear budget length nd
  induction families with
  | nil => simp [mean,sumF]
  | cons r rs ih =>
    have L1 := each r (by simp)
    have L2 := ih (fun a ha=>each a (List.mem_cons_of_mem r ha))
    let a := fun o=> if r.trips μ gap o then (1:ℚ) else 0
    let b := fun o=> if rs.any (fun j=>j.trips μ gap o) then (1:ℚ) else 0
    have add :=
      mean_le M (fun o=>if (r::rs).any (fun j=>j.trips μ gap o) then (1:ℚ) else 0)
        (fun o=>a o+b o) (by
          intro o _;dsimp only [a,b];simp only [List.any_cons]
          exact two_events _ _)
    rw [mean_plus] at add
    change mean M a≤V/gap^2 at L1
    change mean M b≤(rs.length:ℚ)*(V/gap^2) at L2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [add,L1,L2]

end NoFourCircle.OldHistoryClipping
