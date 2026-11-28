import NoFourOnACircleV3_2_ActualSharedProbe
import NoFourOnACircleV3_2_JointSupport
/-! # Common-line fixed-order comparison under the physical law -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots PaperScale SecondGraph SecondGeometry FirstSource FirstDirections
open FirstLineGraph RootTestGeometry RowConditional JointPattern.Grid TwoColourPopulation FixedOrder
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def QueryCompatible (n : ℕ) (I Q : Finset ThirdLayer.Site) :=
  PaperCompatible n (R n) (I.image point) (Q.image point)

private theorem locate {G : List GridPoint} {x : ThirdLayer.Site} (mem : x∈G.map loc) : point x∈G := by
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp mem;exact hp

private theorem image_inside {G : List GridPoint} {I : Finset ThirdLayer.Site}
    (inc : ∀x∈I,x∈G.map loc) : I.image point⊆G.toFinset := by
  intro x hx;obtain ⟨u,um,rfl⟩:=Finset.mem_image.mp hx
  exact List.mem_toFinset.mpr (locate (inc u um))

def leading (n : ℕ) (α β H : ℚ) (I Q : Finset ThirdLayer.Site) : ℚ :=
  if QueryCompatible n I Q then
    (α/n)^I.card*(β/n)^Q.card*PaperPattern.kernels n H (I.toList.map point) (Q.toList.map point)
  else 0

theorem incompatible_probability {n : ℕ} (E : Experiment n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true)
    (I Q : Finset ThirdLayer.Site) (bad : ¬QueryCompatible n I Q) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I Q=0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  rintro ⟨f,s⟩
  have ok :=joint_support E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi support j
  exact bad (ok.mono (image_inside f) (image_inside s))

private theorem heavydir {n : ℕ} {d : Direction} (mem : d∈angleSet n) : point d∈directions (R n) :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,List.mem_toFinset.mp mem,rfl⟩)

theorem actual_line_unique {n : ℕ} (out : List GridPoint) (ok : compatible n (directions (R n)) out.toFinset)
    (d : Direction) (hd : d∈angleSet n) (p : ThirdLayer.Site) :
    ∀x∈out.map loc,aligned d p x=true→∀y∈out.map loc,aligned d p y=true→x=y := by
  intro x hx ax y hy ay
  by_contra ne
  have xm:=List.mem_toFinset.mpr (locate hx)
  have ym:=List.mem_toFinset.mpr (locate hy)
  apply ok.2 _ xm _ ym (fun h=>ne (point_inj h)) ⟨ok.1 xm,point d,heavydir hd,?_⟩
  simp only [aligned,decide_eq_true_eq] at ax ay
  change d.1*(y.2-x.2)=d.2*(y.1-x.1)
  linarith only [ax,ay]

theorem all_axes_unique {n : ℕ} (E : Experiment n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (j : E.law.Ω) (a : Axis) :
    ∀e∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a,
    ∀f∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a,
      e.1∈E.first j→e.2∈E.second j→f.1∈E.first j→f.2∈E.second j→e=f := by
  have ok :=joint_support E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi support j
  let S := (E.law.outcome j).1
  let T := (E.law.outcome j).2
  let R := reflectedPairs (grid n) (MomentVacancy.heavyB (PaperScale.R n)) a
  have edge (e : Chord) (mem : e∈R) (new : e.2∈E.second j) : JointPattern.Grid.heavy n (directions (PaperScale.R n)) (point e.2) (point e.1) := by
    have inside:=ok.2.2.1.1 (List.mem_toFinset.mpr (locate new))
    obtain ⟨d,hd,par⟩:=List.any_eq_true.mp ((mem_pairs _ _ _ _).1 mem).2.2.2.1
    refine ⟨inside,d,List.mem_toFinset.mpr hd,?_⟩
    have val:=of_decide_eq_true par
    unfold parallel at val ⊢
    linarith only [val]
  intro e he f hf eo en fo fn'
  have eq : ProbeGraph.axisOf e.2 e.1=ProbeGraph.axisOf f.2 f.1 :=
    (ProbeGraph.axis_symmetric ..).trans (((mem_pairs _ _ _ _).1 he).2.2.2.2.trans
      (((mem_pairs _ _ _ _).1 hf).2.2.2.2.symm.trans (ProbeGraph.axis_symmetric ..)))
  have id:=ok.2.2.2 _ (List.mem_toFinset.mpr (locate en)) _ (List.mem_toFinset.mpr (locate eo))
    _ (List.mem_toFinset.mpr (locate fn')) _ (List.mem_toFinset.mpr (locate fo)) (edge e he en) (edge f hf fn') eq
  exact Prod.ext (point_inj id.2) (point_inj id.1)

/-- Only compatible Section 3 patterns are used; all geometric exclusions,
the two layers' line constraints, and the common line's n^{-s(F)}
normalization follow from the actual sampler. -/
theorem concrete_fixed_order_line {n : ℕ} (E : Experiment n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (α β ε : ℚ) (εp : 0≤ε)
    (d : Direction) (hd : d∈angleSet n) (p : ThirdLayer.Site) (r : LineRecords.Record ThirdLayer.Site)
    (feasible : supportedRecord ((grid n).filter (fun x=>aligned d p x=true)) r)
    (J : List Test) (realDirs : ∀t∈J,t.dir∈angleSet n)
    (pattern : ∀I Q : Finset ThirdLayer.Site,I.card+Q.card≤2+3*J.length → QueryCompatible n I Q →
      |conditionalCylinder E I Q-(α/n)^I.card*(β/n)^Q.card*PaperPattern.kernels n E.height (I.toList.map point) (Q.toList.map point)|≤
      ε/(n:ℚ)^(I.card+Q.card)) :
    let hb:=MomentVacancy.heavyB (R n)
    let F:=fixedOrder (grid n) hb (recordPoly ((grid n).filter (fun x=>aligned d p x=true)) r) J
    |(∑j∈E.atoms,E.law.mass j*((J.map (obstruction (grid n) hb (E.first j) (E.second j))).prod*
      (if actualRecord d p (E.first j) (E.second j)=r then 1 else 0)))-predicted F (leading n α β E.height)|≤
      ε*((((2+3*J.length+2:ℕ):ℚ)^2)^J.length*(4/(n:ℚ)^recordSize r)) := by
  have nz (e) (em : e∈angleSet n) : e≠(0,0) := by
    have h:=FirstSource.dirs_nonzero (point e) (List.mem_toFinset.mp (heavydir em))
    rintro rfl;exact h.elim (fun g=>g rfl) (fun g=>g rfl)
  have oldon (o) (ho : o∈E.prior.outcomes) (x) (hx : x∈o) : x∈squarePoints n :=
    List.mem_toFinset.mp (((PaperPattern.as_ok n _ o).mpr (support o ho)).1 (List.mem_toFinset.mpr hx))
  have ok (j : E.law.Ω):=joint_support E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi support j
  have lengths (t) (ht : t∈J) : ((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n := by
    apply (Finset.card_le_card (t:=((grid n).filter (fun u=>aligned t.dir t.root u=true))) ?_).trans
      (line_card n t.dir (nz t.dir (realDirs t ht)) t.root)
    intro u hu
    obtain ⟨um,_,al⟩:=Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨um,al⟩
  apply actual_fixed_order_common_line _ _ _ _ n E.nonempty _ d p r feasible (line_card n d (nz d hd) p)
    (fun j _=>first_in_grid E oldon j) (fun j _=>second_in_grid E j)
    (fun j _=>actual_line_unique _ (ok j).2.1 d hd p) (fun j _=>actual_line_unique _ (ok j).2.2.1 d hd p)
    (fun j _=>all_axes_unique E support j) J lengths _ ε εp
  · intro I Q size
    by_cases legal : QueryCompatible n I Q
    · rw [all_joint_probabilities,leading,if_pos legal]
      exact pattern I Q size legal
    · rw [incompatible_probability E support I Q legal,leading,if_neg legal,sub_self,abs_zero]
      positivity

end
end NoFourCircle.ThirdLayer.PopulationTransfer
