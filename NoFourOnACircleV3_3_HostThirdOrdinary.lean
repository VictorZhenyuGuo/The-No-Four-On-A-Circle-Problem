import NoFourOnACircleV3_3_HostThirdDenominator
import NoFourOnACircleV3_3_HostFrozenEntries
import NoFourOnACircleV3_2_OrdinaryCancellation

/-! # Exact cancellation of ordinary host records -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SecondGraph HostKernel PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem ordinary_not_special (d : ThirdLayer.Site) (sp : special d=false) :
    ¬∃ e : Dir, point d=dir e := by
  rintro ⟨e,eq⟩
  have same : d=loc (dir e) := congrArg loc eq
  rw [same] at sp
  cases e <;> simp [special, dir, loc] at sp

theorem ordinary_axis_kernel (D : Data) (rp : 1 ≤ R D.n) (i : SecondGraph.Dir (R D.n))
    (sp : special (direction (R D.n) i)=false) (s : ℤ)
    (g : ThirdLayer.Site × ThirdLayer.Site)
    (hg : g ∈ reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)) :
    D.pairKernel g.1 g.2 = 1 := by
  have pts := (mem_pairs ..).mp hg
  have u := (mem_sites D g.1).mp (List.mem_toFinset.mp pts.1)
  have v := (mem_sites D g.2).mp (List.mem_toFinset.mp pts.2.1)
  let d := point (direction (R D.n) i)
  have chars := MomentVacancy.pair_character i s (point g.1) (point g.2) u.1 v.1
  have pair := chars.mpr ⟨fun eq => pts.2.2.1 (point_inj eq.symm), pts.2.2.2.2⟩
  have real := ReflectionCount.pair_mem pair
  have along : parallel d (point g.1) (point g.2) := by
    have par := real.2.2.2.1
    unfold parallel at par ⊢
    linarith
  have first : point g.1 ∈ line D.n D.host d (point g.1) :=
    (mem_line ..).mpr ⟨u.1, by simp [parallel], u.2⟩
  have second : point g.2 ∈ line D.n D.host d (point g.1) := (mem_line ..).mpr ⟨v.1, along, v.2⟩
  let x : HostFrozenLine.line D.n D.host d (point g.1) := ⟨point g.1, List.mem_toFinset.mpr first⟩
  let y : HostFrozenLine.line D.n D.host d (point g.1) := ⟨point g.2, List.mem_toFinset.mpr second⟩
  have ne : x ≠ y := fun eq => pts.2.2.1 (point_inj (congrArg Subtype.val eq))
  have member : d ∈ dirs (R D.n) := List.mem_map.mpr ⟨_, List.get_mem .., rfl⟩
  have actual := HostFrozenLine.physical_kernel D.host D.H rp d (point g.1) member x y ne
  rw [host_pair_kernel D g.1 g.2 u.1]
  change HostRegularDensity.pairKernel D.n D.host D.H x.val y.val = 1
  rw [actual, HostFrozenLine.K, if_neg (ordinary_not_special _ sp)]

theorem ordinary_occupancy_exact (D : Data) (rp : 1 ≤ R D.n) (d p u : ThirdLayer.Site)
    (hd : d ∈ inventory (R D.n)) (sp : special d=false)
    (hp : p ∈ D.sites) (hu : u ∈ D.sites) (ne : p≠u) (on : aligned d p u=true) :
    D.model.occupancy (ProbeGraph.axisOf p u) =
      D.α*D.β*D.model.pairDensity (ProbeGraph.axisOf p u) := by
  obtain ⟨i,s,rfl,ax⟩ := SquareReference.axis_along d p u hd (site_grid D hp) (site_grid D hu) ne on
  rw [ax]
  change D.occupancy (commonAxis i s) = _
  unfold Data.occupancy
  have weights (g) (hg : g ∈ reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)) :=
    ordinary_axis_kernel D rp i sp s g hg
  simp_rw [Finset.sum_congr rfl (fun g hg => congrArg (fun x : ℚ => (D.α/D.n)*(D.β/D.n)*x) (weights g hg))]
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul]
  change _ = D.α*D.β*(((reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)).card:ℚ)/(D.n:ℚ)^2)
  ring

def referenceSlot (D : Data) (t : Test) :=
  (if t.label then D.β else D.α)*(D.α*D.β)*ordinaryDensity D.model t.dir t.root

theorem ordinary_slot_integral (D : Data) (np : 0 < D.n) (rp : 1 ≤ R D.n) (p d : ThirdLayer.Site) (hp : p∈D.sites) (hd : d∈inventory (R D.n))
    (sp : special d=false) (t : ℚ) :
    let m:=D.model;1-t*m.lambda d p+t*m.lambda d p*LineRecords.average (m.line d p) (m.markSurvival p)=
      1-t*(D.α*D.β)*ordinaryDensity m d p := by
  let m:=D.model
  let L:=m.line d p
  let g (u : ThirdLayer.Site):=m.pairDensity (ProbeGraph.axisOf p u)
  have on (u) (hu : u∈L) : u∈D.sites ∧ aligned d p u=true := by
    obtain ⟨inside,along⟩:=List.mem_filter.mp hu
    exact ⟨inside,along⟩
  have mass (xs : List ThirdLayer.Site) (sub : ∀u∈xs,u∈L) :
      FractionalClipping.total xs (m.markSurvival p)=(xs.length:ℚ)-D.α*D.β*FractionalClipping.total (xs.filter (fun u=>decide (u≠p))) g := by
    induction xs with
    | nil => simp [FractionalClipping.total]
    | cons u xs ih =>
      have previous:=ih (fun x hx=>sub x (List.mem_cons_of_mem u hx))
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at previous ⊢
      rw [previous]
      have geo:=on u (sub u List.mem_cons_self)
      by_cases hit : p=u
      · subst u;simp [Model.markSurvival];ring
      · have occ:=ordinary_occupancy_exact D rp d p u hd sp hp geo.1 hit geo.2
        change m.occupancy (ProbeGraph.axisOf p u)=D.α*D.β*g u at occ
        simp [Model.markSurvival,hit,Ne.symm hit,occ];ring
  have pn : p∈L := List.mem_filter.mpr ⟨hp,by simp [aligned]⟩
  have len : (L.length:ℚ)≠0 := by exact_mod_cast (List.length_pos_of_mem pn).ne'
  have norm : (D.n:ℚ)≠0 :=by exact_mod_cast np.ne'
  change 1-t*m.lambda d p+t*m.lambda d p*LineRecords.average L (m.markSurvival p)=1-t*(D.α*D.β)*ordinaryDensity m d p
  unfold LineRecords.average Model.lambda ordinaryDensity
  rw [mass L (fun _ h=>h)]
  change 1-t*((L.length:ℚ)/D.n)+t*((L.length:ℚ)/D.n)*(((L.length:ℚ)-D.α*D.β*FractionalClipping.total (L.filter _) g)/L.length)=
    1-t*(D.α*D.β)*(FractionalClipping.total (L.filter _) g/D.n)
  field_simp
  ring

/-- Integrating both labelled marks on an ordinary line gives two
independent failure masses, with the actual line length and vacancy table. -/
theorem ordinary_response_exact (D : Data) (np : 0 < D.n) (rp : 1 ≤ R D.n) (p d : ThirdLayer.Site) (hp : p∈D.sites) (hd : d∈inventory (R D.n))
    (sp : special d=false) :
    D.model.freeResponse d p=(1-referenceSlot D ⟨p,d,false⟩)*(1-referenceSlot D ⟨p,d,true⟩) := by
  let m:=D.model
  let L:=m.line d p
  have block:=ordinary_slot_integral D np rp p d hp hd sp
  rw [Model.ordinary_reference _ _ _ sp]
  change (_-D.α*m.lambda d p+D.α*m.lambda d p*LineRecords.average L (m.markSurvival p))*
    (_-D.β*m.lambda d p+D.β*m.lambda d p*LineRecords.average L (m.markSurvival p))=_
  rw [block,block];rfl


end
end NoFourCircle.HostThird
