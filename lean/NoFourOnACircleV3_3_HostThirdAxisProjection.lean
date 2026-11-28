import NoFourOnACircleV3_3_HostThirdLoadCompensation

/-! # Inclusive projected intensity bounds every actual host chord load -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SpecialRanks HostKernel HostAxisMass PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def Data.referenceWeight (D : Data) (d : Direction) (z : Chord) : ℚ :=
  D.α*D.reference z.1 (.partner d false z.2)+D.β*D.reference z.1 (.partner d true z.2)

theorem axis_reference_sum (D : Data) (d : Direction) (a : Axis) :
    D.axisReference d a=(∑z∈reflectedPairs D.sites.toFinset (aligned d) a,D.referenceWeight d z)/(D.n:ℚ)^2 := by
  have plain : D.model.axisReference d a=
      (∑z∈reflectedPairs D.sites.toFinset (aligned d) a,referenceWeight D.model d z)/(D.n:ℚ)^2 := by
    unfold Model.axisReference FractionalClipping.total
    change (D.sites.map (fun x=>(D.sites.map _).sum)).sum/(D.n:ℚ)^2=_
    congr 1
    rw [←List.sum_toFinset _ (sites_nodup D)]
    unfold reflectedPairs
    rw [Finset.sum_filter,show D.sites.toFinset.product D.sites.toFinset=D.sites.toFinset ×ˢ D.sites.toFinset from rfl,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [←List.sum_toFinset _ (sites_nodup D)]
    apply Finset.sum_congr rfl
    intro u _
    simp only [referenceWeight]
    by_cases h:u=p
    · simp [h]
    · simp [h,Ne.symm h]
  rw [Data.axisReference,plain,←mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [Data.referenceWeight,Data.reference,referenceWeight,Data.model]
  ring

theorem chord_projection (D : Data) (w : LoadWindow D) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (e : Key) (eq : point (direction (R D.n) i)=dir e) :
    let b:=direction (R D.n) i
    let a:=commonAxis i s
    (∑z∈reflectedPairs D.sites.toFinset (aligned b) a,D.partnerDensity (point b) (point z.1) (point z.2))/(D.n:ℚ)^2≤D.projected a := by
  intro b a
  let P:=reflectedPairs D.sites.toFinset (aligned b) a
  let B (v : Key) (p : Site) (u : GridPoint) := if Pools.axis (dir v) (Pools.polar (dir v) (point p) u)=a then D.partnerDensity (dir v) (point p) u else 0
  let L (v : Key) (p : Site) := ((line D.n D.host (dir v) (point p)).map (B v p)).sum
  let G (v : Key) := ∑p∈D.sites.toFinset,L v p
  let fourKeys : List Key := [.row,.column,.rising,.falling]
  have B0 (v p u) : 0≤B v p u := by
    unfold B
    split
    · exact (mul_nonneg (mul_nonneg w.first.1 w.second.1) (host_kernel_bounds D.n D.host w.width ..).1).trans
        (partner_lower D w.positive w.width w.first w.second _ _ _ (dir_nonzero v))
    · exact le_rfl
  have LP (v p) (z) (hz : z∈(line D.n D.host (dir v) (point p)).map (B v p)) : 0≤z := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact B0 _ _ _
  have L0 (v p) : 0≤L v p := List.sum_nonneg (LP v p)
  have same : Set.InjOn Prod.fst (P : Set Chord) := by
    intro x hx y hy xy
    have xx:=((mem_pairs ..).mp hx).2.2.2.2
    have yy:=((mem_pairs ..).mp hy).2.2.2.2
    rw [xy] at xx
    exact Prod.ext xy (ProbeGraph.opposite_unique (xx.trans yy.symm))
  have sub : P.image Prod.fst⊆D.sites.toFinset := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact ((mem_pairs ..).mp hx).1
  have each (z) (hz : z∈P) : D.partnerDensity (point b) (point z.1) (point z.2)≤L e z.1 := by
    obtain ⟨h1,h2,hne,al,ax⟩ := (mem_pairs ..).mp hz
    have p := (mem_sites D _).mp (List.mem_toFinset.mp h1)
    have q := (mem_sites D _).mp (List.mem_toFinset.mp h2)
    have along : parallel (point b) (point z.1) (point z.2) := of_decide_eq_true al
    have mem : point z.2∈line D.n D.host (dir e) (point z.1) := (mem_line ..).mpr ⟨q.1,eq ▸ along,q.2⟩
    have pr := (MomentVacancy.pair_character i s (point z.1) (point z.2) p.1 q.1).mpr
      ⟨fun h=>hne ((congrArg loc h).symm),ax⟩
    have pol : Pools.polar (dir e) (point z.1) (point z.2)=s := eq ▸ (ReflectionCount.pair_mem pr).2.2.2.2
    have key : Pools.axis (dir e) (Pools.polar (dir e) (point z.1) (point z.2))=a := by
      rw [pol]
      exact congrArg (fun t=>Pools.axis t s) eq.symm
    have hit:=List.mem_map_of_mem (f:=B e z.1) mem
    rw [show B e z.1 (point z.2)=D.partnerDensity (point b) (point z.1) (point z.2) from by
      dsimp only [B]
      rw [if_pos key]
      exact congrArg (fun d=>D.partnerDensity d _ _) eq.symm] at hit
    exact List.single_le_sum (LP e z.1) _ hit
  have projected : D.projected a=(fourKeys.map G).sum/(D.n:ℚ)^2 := by
    unfold Data.projected
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    dsimp only [G]
    rw [List.sum_toFinset _ (sites_nodup D)]
    simp only [Data.sites,List.map_map,Function.comp_def]
    rfl
  rw [projected]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑z∈P,L e z.1 := Finset.sum_le_sum each
    _ = ∑p∈P.image Prod.fst,L e p := (Finset.sum_image (fun _ hx _ hy h=>same hx hy h)).symm
    _ ≤ G e := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>L0 _ _)
    _ ≤ (fourKeys.map G).sum := by
      apply List.single_le_sum (fun z hz=>by obtain ⟨u,_,rfl⟩:=List.mem_map.mp hz;exact Finset.sum_nonneg (fun p _=>L0 u p))
      exact List.mem_map_of_mem (f:=G) (by cases e <;> simp [fourKeys])

theorem projected_compensation_cap (D : Data) (w : LoadWindow D) (a : Axis) :
    D.model.compensate a*(D.prefactor*D.projected a)≤1 := by
  let t:=max (1-D.occupancy a) (D.prefactor*D.projected a)
  have lower : 0≤t := (sub_nonneg.mpr (w.trial a)).trans (le_max_left ..)
  by_cases zero:t=0
  · change (1/t)*(D.prefactor*D.projected a)≤1
    simp [zero]
  · have pos : 0<t := lt_of_le_of_ne lower (Ne.symm zero)
    change (1/t)*(D.prefactor*D.projected a)≤1
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one pos).mpr (le_max_right ..)

end
end NoFourCircle.HostThird
