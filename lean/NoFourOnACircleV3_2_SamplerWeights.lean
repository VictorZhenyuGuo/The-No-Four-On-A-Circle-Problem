import NoFourOnACircleV3_2_SecondLaw
import NoFourOnACircleV3_2_FirstSource
import NoFourOnACircleV3_2_FullPattern

/-! # Exact agreement between the sampled four-direction weight and its polynomial
in the first-layer history. -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstSource RootTestGeometry JointPattern JointPattern.Grid
open scoped BigOperators
noncomputable section

def oldSites (n : ℕ) (o : List GridPoint) : Finset (Site n) :=
  Finset.univ.filter (fun i=>label i∈o)

theorem old_mem {n : ℕ} {o : List GridPoint} {u : Site n} : u∈oldSites n o ↔ label u∈o := by
  simp [oldSites]

theorem old_sites_image {n : ℕ} (o : List GridPoint) (sub : ∀x∈o,x∈squarePoints n) :
    (oldSites n o).image label=o.toFinset := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hh,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (old_mem.mp hh)
  · intro h
    obtain ⟨i,rfl⟩ := (board_label n x).mp (sub _ (List.mem_toFinset.mp h))
    exact Finset.mem_image.mpr ⟨i,old_mem.mpr (List.mem_toFinset.mp h),rfl⟩

def vector (e : JointPattern.Grid.Dir) : ℤ×ℤ := ((dir e).x,(dir e).y)

theorem aligned_iff {n : ℕ} (e : JointPattern.Grid.Dir) (p u : Site n) :
    intercept (vector e) u=intercept (vector e) p ↔ parallel (dir e) (label p) (label u) := by
  dsimp only [vector,intercept,parallel,label,point]
  constructor <;> intro h <;> linarith only [h]

theorem factor_poly {n : ℕ} (old : Finset (Site n)) (M : Finset GridPoint)
    (image : old.image label=M) (ds : Finset GridPoint) (legal : compatible n ds M)
    (H : ℚ) (p : Site n) (e : JointPattern.Grid.Dir) (hd : dir e∈ds) :
    let l : Line := ⟨label p,e⟩
    rootFactor H old p (vector e)=1+∑x∈(l.slot n H).line,(l.slot n H).coeff x*event M {x} := by
  let l : Line := ⟨label p,e⟩
  have on {u : Site n} (h : intercept (vector e) u=intercept (vector e) p) : label u∈l.carrier n :=
    mem_carrier.mpr ⟨List.mem_toFinset.mpr ((board_label n _).2 ⟨u,rfl⟩),(aligned_iff e p u).mp h⟩
  have onlyOne {x y : GridPoint} (hx : x∈l.carrier n ∩ M) (hy : y∈l.carrier n ∩ M) : x=y :=
    Finset.card_le_one_iff.mp (matched_carrier l hd legal) hx hy
  change rootFactor H old p (vector e)=1+∑x∈l.carrier n,(if x=label p then 0 else
    AxisAssignments.AllLine.gridKernel n H (label p) (dir e) x-1)*event M {x}
  rw [rootFactor]
  cases h : partner old (vector e) p with
  | none =>
    have absent (x) (hx : x∈l.carrier n) (ne : x≠label p) : x∉M := by
      intro seen
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (image ▸ seen)
      have hit : (oldCandidates old (vector e) p).Nonempty :=
        ⟨u,Finset.mem_filter.mpr ⟨hu,fun eq=>ne (congrArg label eq),(aligned_iff ..).mpr (mem_carrier.mp hx).2⟩⟩
      simp [partner,hit] at h
    rw [Finset.sum_eq_zero (fun x hx=>by
      by_cases eq : x=label p
      · simp [eq]
      · simp [event,absent x hx eq])]
    simp
  | some u =>
    have spec := partner_spec h
    have seen : label u∈M := image ▸ Finset.mem_image_of_mem label spec.1
    have hu := on spec.2.2
    have diff : label u≠label p := fun eq=>spec.2.1 (label_inj eq)
    rw [Finset.sum_eq_single_of_mem (label u) hu]
    · change AxisAssignments.AllLine.gridKernel n H (label p) (dir e) (label u) = _
      simp [event,seen,diff]
    · intro x hx different
      have absent : x∉M := fun hm=>different (onlyOne (Finset.mem_inter.mpr ⟨hx,hm⟩) (Finset.mem_inter.mpr ⟨hu,seen⟩))
      simp [event,absent]

private theorem weights_append (M : Finset GridPoint) (a b : List (Slot GridPoint)) :
    weight M (a++b)=weight M a*weight M b := by
  induction a with
  | nil => simp [weight]
  | cons t a ih => simp [weight,ih,mul_assoc]

theorem weights_raw {n : ℕ} (old : Finset (Site n)) (o : List GridPoint) (image : old.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (special : ∀e,dir e∈ds)
    (H : ℚ) (target : List (Site n)) :
    Nibble.product (target.map (rootWeight H old))=PaperPattern.raw n H (target.map label) o := by
  have atRoot (p : Site n) : rootWeight H old p=allWeight n H o.toFinset (rootLines (label p)) := by
    have a:=factor_poly old _ image ds legal H p .row (special _)
    have b:=factor_poly old _ image ds legal H p .column (special _)
    have c:=factor_poly old _ image ds legal H p .rising (special _)
    have d:=factor_poly old _ image ds legal H p .falling (special _)
    exact congrArg₂ (·*·) a (congrArg₂ (·*·) b (congrArg₂ (·*·) c (congrArg₂ (·*·) d rfl)))
  induction target with
  | nil => rfl
  | cons p ps ih =>
    change rootWeight H old p*Nibble.product (ps.map (rootWeight H old))=
      weight o.toFinset (((rootLines _++_).map (fun l=>Line.slot l n H)))
    rw [List.map_append,weights_append,atRoot,ih]
    rfl
end
end NoFourCircle.SecondGraph
