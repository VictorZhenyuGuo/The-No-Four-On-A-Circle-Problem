import NoFourOnACircleV3_3_HostTableReferenceGeometry

/-! # The formal probability of a complete physical line assignment -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def atLine {n host} (d p : Site) (u v : Option (line n host (point d) (point p))) : Demand n host :=
  ⟨point d,point p,u,v⟩

theorem reference_entry_sum {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site) (board : p∈(HostTransfer.modelData E).sites)
    (f : LineRecords.Record Site→ℚ) :
    let d:=direction (R n) i
    let m:=(HostTransfer.modelData E).model
    let L:=line n host (point d) (point p)
    (∑x : Option L,∑y : Option L,independent (atLine d p x y) E.α E.β E.H*f (siteRecord (x,y)))=
      LineRecords.expectation (m.line d p) (E.α*m.lambda d p) (E.β*m.lambda d p) (m.K d) f := by
  intro d m L
  have on : point p∈L:=List.mem_toFinset.mpr ((HostThird.model_line_point (HostTransfer.modelData E) d p p).mp
    (HostThird.model_self (HostTransfer.modelData E) d p board))
  have N : (Fintype.card L:ℚ)≠0:=Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨point p,on⟩⟩).ne'
  have hn : (n:ℚ)≠0:=Nat.cast_ne_zero.mpr (by have z:=E.positive;omega)
  let C:ℚ:=Fintype.card L
  let a:=E.α/(n:ℚ)
  let b:=E.β/(n:ℚ)
  let lf (x : L):=f (.first (loc x.val))
  let rf (x : L):=f (.second (loc x.val))
  let both (x y : L):=K n host E.H (point d) x y*f (.both (loc x.val) (loc y.val))
  have mass (x y : Option L) : independent (atLine d p x y) E.α E.β E.H*f (siteRecord (x,y))=
      match x,y with
      | none,none=>(1-a*C)*(1-b*C)*f .empty
      | some u,none=>a*(1-b*C)*lf u
      | none,some v=>b*(1-a*C)*rf v
      | some u,some v=>a*b*both u v := by
    cases x <;> cases y <;> simp [atLine,independent,HostFrozenLine.density,size,siteRecord,lf,rf,both,a,b,C,L] <;> ring <;> simp
  have avg (g : Site→ℚ) : LineRecords.average (m.line d p) g=(∑x : L,g (loc x.val))/C := by
    rw [LineRecords.average,total_line_sum E d p,line_cardinal E d p]
  have lam : m.lambda d p=C/n :=by rw [Model.lambda,line_cardinal E d p];rfl
  have twice : LineRecords.average (m.line d p) (fun x=>LineRecords.average (m.line d p) (fun y=>m.K d x y*f (.both x y)))=
      (∑x : L,∑y : L,both x y)/C^2 := by
    rw [avg]
    simp only [avg]
    have eq (x y : L) : m.K d (loc x.val) (loc y.val)*f (.both (loc x.val) (loc y.val))=both x y :=by rw [ref_kernel E i p x y]
    simp only [eq]
    simp only [div_eq_mul_inv,←Finset.sum_mul,mul_assoc,pow_two,mul_inv_rev]
  simp_rw [mass]
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_option]
  rw [LineRecords.expectation,twice,avg,avg,lam]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  dsimp only [lf,rf]
  change C≠0 at N
  dsimp only [a,b]
  field_simp [N,hn]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
