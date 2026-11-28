import NoFourOnACircleV3_3_HostThirdCap

/-! # Charging the actual host line loss to physical bisectors -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open FirstSource FirstDirections RootTestGeometry RootTestVariance
open JointPattern.Grid HostKernel HostAxisMass SpecialRanks PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem host_polar_label (D : Data) (e : Key) (p q : GridPoint)
    (hp : p∈allowed D.n D.host) (hq : q∈line D.n D.host (dir e) p) :
    ∃s∈Finset.range (2*D.n-1), Pools.polar (dir e) p q=SpecialProjection.label D.n e s := by
  have fp : p∈HostAxisMass.fiber D.n D.host e (HostAxisMass.key D.n e p) :=
    (mem_fiber ..).mpr ⟨(List.mem_filter.mp hp).1,of_decide_eq_true (List.mem_filter.mp hp).2,rfl⟩
  have fq : q∈HostAxisMass.fiber D.n D.host e (HostAxisMass.key D.n e p) := by
    rw [fiber_eq_line fp]; exact hq
  obtain ⟨s,hs,on⟩ := physical_label_exists D.n D.host e _ fp fq
  exact ⟨s,hs,(physical_label_iff D.n D.host e _ fp fq s).mpr on⟩

theorem host_physical_bisector (D : Data) (rp : 1≤PaperScale.R D.n) (e : Key) (p q : GridPoint)
    (hp : p∈squarePoints D.n) (hq : q∈line D.n D.host (dir e) p) (ne : q≠p) :
    ProbeGraph.axisOf (loc p) (loc q)=Pools.axis (dir e) (Pools.polar (dir e) p q) := by
  obtain ⟨i,di⟩ := special_index D.n rp e
  have hq' := (mem_line ..).mp hq
  have t:=MomentVacancy.pair_character i (Pools.polar (dir e) p q) p q hp hq'.1
  rw [di] at t
  apply (t.mp ?_).2
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq'.1,decide_eq_true ⟨ne,?_,rfl⟩⟩,rfl⟩⟩
  have g := hq'.2.1
  unfold parallel at g ⊢
  linarith

private theorem total_physical (D : Data) (d p : Site) (f : Site→ℚ) :
    FractionalClipping.total (D.model.line d p) f =
      ∑q∈(line D.n D.host (point d) (point p)).toFinset,f (loc q) := by
  rw [model_line, List.sum_toFinset _ (line_nodup D.n D.host (point d) (point p))]
  simp [FractionalClipping.total,List.map_map,Function.comp_def]

theorem direction_charge (D : Data) (np : 0<D.n) (positive : 0<D.density)
    (rp : 1≤PaperScale.R D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1)
    (trial : ∀a,D.occupancy a≤1) (e : Key) :
    (∑p∈(allowed D.n D.host).toFinset,D.prefactor*lineLoss D (loc (dir e)) (loc p)) ≤
      (D.n:ℚ)*directionExcess D e := by
  let S := Finset.range (2*D.n-1)
  let A := fun s : ℕ => Pools.axis (dir e) (SpecialProjection.label D.n e s)
  let P := (allowed D.n D.host).toFinset
  let L := fun p => (line D.n D.host (dir e) p).toFinset
  let v := fun p q => D.partnerDensity (dir e) p q
  let b := fun p q (s:ℕ) => if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then D.prefactor*v p q else 0
  let g := fun s => lostGate D (A s)
  have gate s : 0≤g s := (label_charge D np positive rp hh aa bb e s (trial _)).1
  have fp : 0≤D.prefactor := by have f := (prefactor_and_mass D positive (density_bounds D).2).1; linarith
  have vp p q : 0≤v p q := (mul_nonneg (mul_nonneg aa.1 bb.1) (host_kernel_bounds D.n D.host hh _ _ _).1).trans
    (partner_lower D np hh aa bb _ _ _ (dir_nonzero e))
  have bp p q s : 0≤b p q s := by unfold b; split; exact mul_nonneg fp (vp p q); rfl
  have single (p) (hp:p∈P) (q) (hq:q∈L p) :
      D.prefactor*((1-survive D.model (loc p) (loc q))*v p q) ≤ ∑s∈S,b p q s*g s := by
    obtain ⟨s,hs,on⟩ := host_polar_label D e p q (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
    have le : b p q s*g s≤∑j∈S,b p q j*g j :=
      Finset.single_le_sum (fun j _=>mul_nonneg (bp p q j) (gate j)) hs
    by_cases eq : q=p
    · subst q
      simpa [survive] using (mul_nonneg (bp p p s) (gate s)).trans le
    · have ax := host_physical_bisector D rp e p q (List.mem_filter.mp (List.mem_toFinset.mp hp)).1 (List.mem_toFinset.mp hq) eq
      have off : loc q≠loc p := fun z=>eq (congrArg point z)
      rw [on] at ax
      change ProbeGraph.axisOf (loc p) (loc q)=A s at ax
      rw [survive,if_neg off,ax]
      unfold b at le
      rw [if_pos on] at le
      exact (show D.prefactor*((1-D.model.compensate (A s)*(1-D.occupancy (A s)))*v p q)=D.prefactor*v p q*g s by dsimp [g,lostGate]; ring).le.trans le
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have block s : (∑p∈P,∑q∈L p,b p q s)=(D.n:ℚ)^2*(D.prefactor*D.projected (A s)) := by
    rw [projected_block]
    have nd : (allowed D.n D.host).Nodup := (gridRows_nodup D.n 0 D.n).sublist List.filter_sublist
    have scale p q s : b p q s = D.prefactor*(if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then v p q else 0) := by
      unfold b
      split <;> simp
    simp_rw [scale,←Finset.mul_sum]
    have ident : (∑p∈P,∑q∈L p,if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then v p q else 0)=
        sumF (allowed D.n D.host) (fun p=>sumF (line D.n D.host (dir e) p) (fun q=>if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then v p q else 0)) := by
      unfold sumF
      rw [←List.sum_toFinset _ nd]
      apply Finset.sum_congr rfl
      intro p _
      exact List.sum_toFinset _ (line_nodup D.n D.host (dir e) p)
    rw [ident]
    field_simp
    rfl
  change (∑p∈P,D.prefactor*(FractionalClipping.total _ _/(D.n:ℚ)))≤_
  simp_rw [total_physical,←mul_div_assoc,Finset.mul_sum,div_eq_mul_inv]
  rw [←Finset.sum_mul,←div_eq_mul_inv]
  apply (div_le_iff₀ nr).mpr
  apply (Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum (single p hp))).trans_eq
  simp only [Finset.sum_comm (s:=L _) (t:=S),Finset.sum_comm (s:=P) (t:=S),←Finset.sum_mul,block]
  simp only [mul_assoc ((D.n:ℚ)^2)]
  simp_rw [show ∀s,D.prefactor*D.projected (A s)*g s=max (D.prefactor*D.projected (A s)+D.occupancy (A s)-1) 0 from
    fun s=>(label_charge D np positive rp hh aa bb e s (trial _)).2]
  rw [←Finset.mul_sum]
  dsimp [directionExcess,S,A]
  ring

end
end NoFourCircle.HostThird
