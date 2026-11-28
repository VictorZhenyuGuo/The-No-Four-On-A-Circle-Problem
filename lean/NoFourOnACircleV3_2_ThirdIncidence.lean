import NoFourOnACircleV3_2_ThirdGraph
import NoFourOnACircleV3_2_GeometricChecks

/-! # Decoding the shared physical third-layer incidence graph -/
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FirstSource SecondGeometry PaperPattern.Rejection
open JointPattern.Grid JointPattern.Codegree JointPattern.SharedAxes RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

theorem board_site {n} (p : Site n) : label p∈board n:=List.mem_toFinset.mpr ((board_label ..).mpr ⟨p,rfl⟩)
theorem dir_mem {r} (i : Dir r) : point (direction r i)∈directions r:=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)

def touches {n r} (old : Bool→Finset (Site n)) (p : Site n) (v : Resource n r) := ∃x : Col×Dir r,resource old p x=v

private theorem ax_index {n r} (old : Bool→Finset (Site n)) (p : Site n) (d e : Dir r) (t) (c : ℤ)
    (eq : axisAt old e p t=.axis d c) : e=d:=by
  have H:=congrArg role eq
  rw [role_axis] at H
  exact congrArg Prod.snd (finProdFinEquiv.injective H)

theorem touches_line {n r} (old : Bool→Finset (Site n)) (p : Site n) (d : Dir r) (c : ℤ) :
    touches old p (.line d c) ↔ FirstLineGraph.intercept (direction r d) p=c := by
  constructor
  · rintro ⟨⟨j,e⟩,eq⟩
    cases j with
    | inl z =>
      change Resource.line e _=Resource.line d c at eq
      cases eq;rfl
    | inr t =>
      change axisAt old e p t=Resource.line d c at eq
      unfold axisAt at eq;split at eq <;> contradiction
  · intro h;exact ⟨(.inl (),d),congrArg (Resource.line d) h⟩

theorem touches_axis {n r} (old : Bool→Finset (Site n)) (p : Site n) (d : Dir r) (c : ℤ) :
    touches old p (.axis d c) ↔ ∃t u, partner (old t) (direction r d) p=some u ∧ polar (direction r d) p u=c := by
  have a : touches old p (.axis d c) ↔ ∃t,axisAt old d p t=.axis d c:=by
    constructor
    · rintro ⟨⟨j,e⟩,eq⟩
      cases j with
      | inl z => contradiction
      | inr t => cases ax_index old p d e t c eq;exact ⟨t,eq⟩
    · rintro ⟨t,eq⟩;exact ⟨(.inr t,d),eq⟩
  rw [a,has_axis];apply exists_congr;intro t
  simp [address,Option.map_eq_some_iff]

theorem touches_private {n r} (old : Bool→Finset (Site n)) (p q : Site n) (d : Dir r) (t : Bool)
    (h : touches old p (.privateAxis d t q)) : p=q:=by
  obtain ⟨⟨j,e⟩,eq⟩:=h
  cases j with
  | inl z => contradiction
  | inr t =>
    change axisAt old e p t=Resource.privateAxis d _ q at eq
    unfold axisAt at eq;split at eq <;> injection eq

def axisOfLabel {r} (d : Dir r) (c : ℤ) := Pools.axis (point (direction r d)) c

def oldBoth {n} (old : Bool→Finset (Site n)) := old false∪old true

theorem axis_facts {n r} (old : Bool→Finset (Site n)) (p : Site n) (d : Dir r) (c : ℤ)
    (h : touches old p (.axis d c)) :
    axisOfLabel d c∈Pools.axes (directions r) r n ∧
    (mirror n (axisOfLabel d c) (label p)).Nonempty ∧
      mirror n (axisOfLabel d c) (label p)⊆(oldBoth old).image label := by
  obtain ⟨t,u,hu,pol⟩:=(touches_axis old p d c).mp h
  have spec:=partner_spec hu
  have nz:=nz_dir (dir_mem d)
  have axisEq : ProbeGraph.axisOf (coordinates p) (coordinates u)=axisOfLabel d c := by
    funext z;apply propext
    rw [axis_equation _ p u nz spec.2.1.symm spec.2.2.symm,pol];rfl
  have polb : c∈Pools.labels r n:=by
    rw [←pol];exact Pools.polar_in (small_dir (dir_mem d)) (board_site p) (board_site u)
  have mem : label u∈mirror n (axisOfLabel d c) (label p):=
    mirror_mem.mpr ⟨board_site u,fun e=>spec.2.1 (label_inj e),axisEq⟩
  refine ⟨Finset.mem_image.mpr ⟨(point (direction r d),c),Finset.mem_product.mpr ⟨dir_mem d,polb⟩,rfl⟩,⟨_,mem⟩,?_⟩
  intro y hy;rw [(Finset.card_le_one_iff.mp (mirror_one ..)) hy mem]
  apply Finset.mem_image_of_mem
  cases t with
  | false => exact Finset.mem_union_left _ spec.1
  | true => exact Finset.mem_union_right _ spec.1

end
end NoFourCircle.ThirdGraph
