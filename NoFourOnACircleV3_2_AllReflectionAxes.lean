import NoFourOnACircleV3_2_ReflectionAxis
import NoFourOnACircleV3_2_AllAxisVacancy

/-! # Every resource axis from the statement of the manuscript -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section

/-- The endpoints need not be on the square. This is the quantifier in
the manuscript's formal resource-moment comparison. -/
theorem lattice_axis_eq {n} (i : Index (R n)) (p u : Site) (ne : u≠p)
    (on : aligned (direction (R n) i) p u=true) :
    let d:=direction (R n) i
    ProbeGraph.axisOf p u=commonAxis i (d.1*(p.1+u.1)+d.2*(p.2+u.2)):=by
  intro d
  have nz : d.1≠0 ∨ d.2≠0:=dirs_nonzero (point d) (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩ : point d∈dirs (R n))
  funext z;apply propext
  let x:=u.1-p.1;let y:=u.2-p.2
  let A:=z.1-(p.1+u.1);let B:=z.2-(p.2+u.2)
  have perp : d.1*y=d.2*x:=of_decide_eq_true on
  have delta : x≠0 ∨ y≠0:=by by_contra! h;apply ne;apply Prod.ext <;> dsimp [x,y] at h <;> omega
  have L : ProbeGraph.axisOf p u z ↔ x*A+y*B=0:=by
    unfold ProbeGraph.axisOf;dsimp only [x,y,A,B];ring_nf
  have Rf : (commonAxis i (d.1*(p.1+u.1)+d.2*(p.2+u.2))) z ↔ d.1*A+d.2*B=0:=by
    change d.1*z.1+d.2*z.2=d.1*(p.1+u.1)+d.2*(p.2+u.2) ↔ _
    dsimp [A,B];constructor <;> intro h <;> linarith
  rw [L,Rf]
  constructor
  · intro h;rcases delta with h'|h'
    · exact (Int.mul_eq_zero.mp (show x*(d.1*A+d.2*B)=0 by linear_combination d.1*h-B*perp)).resolve_left h'
    · exact (Int.mul_eq_zero.mp (show y*(d.1*A+d.2*B)=0 by linear_combination d.2*h+A*perp)).resolve_left h'
  · intro h;rcases nz with h'|h'
    · exact (Int.mul_eq_zero.mp (show d.1*(x*A+y*B)=0 by linear_combination x*h+B*perp)).resolve_left h'
    · exact (Int.mul_eq_zero.mp (show d.2*(x*A+y*B)=0 by linear_combination y*h-A*perp)).resolve_left h'

theorem full_axis_second {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (b : Direction) (hb : b∈(model E).dirs) (p u : Site) (along : aligned b p u=true) (neq : u≠p) :
    let a:=ProbeGraph.axisOf p u
    |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  obtain ⟨i,hs⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hs
  subst b
  dsimp only;rw [lattice_axis_eq i p u neq along]
  exact axis_second_at E law w rank omissions i _

end
end NoFourCircle.ThirdLayer.MergedRootLines
