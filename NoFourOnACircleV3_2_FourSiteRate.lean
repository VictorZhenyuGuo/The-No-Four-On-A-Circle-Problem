import NoFourOnACircleV3_2_ActualSharedProbe
import NoFourOnACircleV3_2_PairKernel
/-! # Section 3 one-column rates at the actual shared-vacancy two-root sum -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open PaperScale SecondGraph SecondGeometry FirstDirections FirstLineGraph FirstSource RootTestGeometry RowConditional
open RootTestVariance TwoColourPopulation JointPattern.Grid TwoAxisRoots AxisVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def trueKernel (n : ℕ) (H : ℚ) (u p : ThirdLayer.Site) :=
  RegularDensity.pairKernel n H (point u) (point p)

def gapAtOrder (n : ℕ) (H : ℚ) (t : ℕ) : ℝ :=
  (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((t:ℝ)+1)*Real.log (((H:ℝ)+2)*((t:ℝ)+2)))

theorem gap_mono {n : ℕ} {H : ℚ} (hp : 2<H) {s t : ℕ} (order : s≤t) :
    gapAtOrder n H s≤gapAtOrder n H t := by
  have Hpos : (0:ℝ)<H+2 := by exact_mod_cast (by linarith : (0:ℚ)<H+2)
  have H1 : (1:ℝ)≤H+2 := by exact_mod_cast (by linarith : (1:ℚ)≤H+2)
  have ord : (s:ℝ)≤t := by exact_mod_cast order
  have log0 : 0≤Real.log (((H:ℝ)+2)*((s:ℝ)+2)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le H1 (by linarith only [Nat.cast_nonneg (α:=ℝ) s]))
  have monotone : Real.log (((H:ℝ)+2)*((s:ℝ)+2))≤Real.log (((H:ℝ)+2)*((t:ℝ)+2)) :=
    Real.log_le_log (mul_pos Hpos (by positivity)) (mul_le_mul_of_nonneg_left (by linarith) Hpos.le)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (by linarith only [ord] : 66*((s:ℝ)+1)≤66*((t:ℝ)+1))
    monotone log0 (by positivity))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem any_direction_ordinary {n : ℕ} (rp : 1≤R n) (H : ℚ) (p q : ThirdLayer.Site) (off : ¬SharedProbe.near (angleSet n) p q) :
    trueKernel n H p q=1 := by
  apply RegularDensity.ordinary_pair
  intro e par
  have h:=dirs_special rp e
  obtain ⟨d,hd,equ⟩:=List.mem_map.mp h
  rw [←equ] at par
  apply off;refine Or.inr ⟨d,List.mem_toFinset.mpr hd,?_⟩
  simp only [aligned,decide_eq_true_eq]
  change d.1*(p.2-q.2)=d.2*(p.1-q.1) at par
  linarith only [par]

private theorem max_cast {n : ℕ} (E : Experiment n) (α β ε : ℚ) (K : ThirdLayer.Site→ThirdLayer.Site→ℚ)
    (e : ℝ) (first : ((ε*α^2:ℚ):ℝ)≤e)
    (four : ∀I⊆grid n,∀w∈grid n,I.card≤3 →SharedProbe.Compatible (angleSet n) I w→((defect E α β K I w:ℚ):ℝ)≤e) :
    ((fourSiteError E α β ε K:ℚ):ℝ)≤e := by
  have mem:=Finset.max'_mem (defectValues E α β ε K) (Finset.insert_nonempty _ _)
  change fourSiteError E α β ε K∈defectValues E α β ε K at mem
  rcases Finset.mem_insert.mp mem with eq|inSet
  · rwa [eq]
  · obtain ⟨⟨I,w⟩,hm,eq⟩:=Finset.mem_image.mp inSet
    obtain ⟨inBoth,degree,good⟩:=Finset.mem_filter.mp hm
    obtain ⟨ib,wb⟩:=Finset.mem_product.mp inBoth
    rw [←eq]
    exact four I (Finset.mem_powerset.mp ib) w wb degree good

/-- This is the single-second-site specialization of the original Section
3 statement. It keeps the finite law and kernels of that section intact. -/
def OneColumnBound {n : ℕ} (E : Experiment n) (α β : ℚ) : Prop :=
  ∀(I : List GridPoint) (p : FirstLineGraph.Site n),
    I.Nodup → gridOK n (dirs (R n)) I=true → gridOK n (dirs (R n)) [label p]=true →
    label p∉I → I.length+1≤R n → distinctChords n (directions (R n)) I.toFinset {label p} →
    let V:=E.law.average (fun o=>occurs I o.1*occurs [label p] o.2)
    ((|(n:ℚ)^(I.length+1)*V-α^I.length*β*PaperPattern.kernels n E.height I [label p]|:ℚ):ℝ)≤
      gapAtOrder n E.height (I.length+1)

theorem four_site_rate {n : ℕ} (E : Experiment n) (α β ε : ℚ) (rank : 4≤R n)
    (bound : OneColumnBound E α β) :
    ((fourSiteError E α β ε (trueKernel n E.height):ℚ):ℝ)≤max ((ε*α^2:ℚ):ℝ) (gapAtOrder n E.height 4) := by
  apply max_cast E α β ε _ _ (le_max_left _ _)
  intro I ig w wg deg compatible
  obtain ⟨a,b⟩:=Finset.mem_product.mp wg
  obtain ⟨i,hi,ei⟩:=Finset.mem_image.mp a
  obtain ⟨j,hj,ej⟩:=Finset.mem_image.mp b
  let v : Fin n×Fin n:=(⟨i,Finset.mem_range.mp hi⟩,⟨j,Finset.mem_range.mp hj⟩)
  let p : FirstLineGraph.Site n:=finProdFinEquiv v
  have id : coordinates p=w:=by simpa only [coordinates,p,Equiv.symm_apply_apply,v] using Prod.ext ei ej
  have label_id : label p=point w:=congrArg point id
  let X:=I.toList.map point
  have len : X.length=I.card:=by simp [X]
  have img : X.toFinset=I.image point:=by ext;simp [X]
  have ok:=first_legal_root I ig compatible.2
  have singleOk : gridOK n (dirs (R n)) [label p]=true := by
    have bp : label p∈squarePoints n := (board_label n _).mpr ⟨p,rfl⟩
    simp [gridOK,bp]
  have dis : label p∉X := by
    rintro h;obtain ⟨u,um,eq⟩:=List.mem_map.mp h
    exact compatible.1 ((point_inj (eq.trans label_id)) ▸ (Finset.mem_toList.mp um))
  have ax : distinctChords n (directions (R n)) X.toFinset {label p} := by
    rintro u hu x _ v' hv y _ _ _ vEq
    obtain rfl:=Finset.mem_singleton.mp hu
    obtain rfl:=Finset.mem_singleton.mp hv
    exact ⟨rfl,congrArg point (ProbeGraph.opposite_unique vEq)⟩
  have physical:=bound X p (I.nodup_toList.map point_inj) ok singleOk dis (by omega) ax
  let V:=E.law.average (fun o=>occurs X o.1*occurs [label p] o.2)
  have joint:=joint_probability E I [p]
  have folded:=TwoColourPopulation.joint_event E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi X [p]
  change V=mean E.prior (fun o=>occurs X o*E.val o [p]) at folded
  have evt : conditionalCylinder E I {w}=V := by
    rw [←all_joint_probabilities]
    simpa only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,id]
      using joint.trans folded.symm
  have oldOk:= (PaperPattern.as_ok n (dirs (R n)) X).mpr ok
  rw [img] at oldOk
  have cols:=RegularDensity.singleton_column n E.height (directions (R n)) I w
    (fun e=>List.mem_toFinset.mpr (dirs_special (by omega) e)) oldOk
  have nr : (0:ℚ)<n := by exact_mod_cast E.nonempty
  have scaled : (α/(n:ℚ))^I.card*(β/n)*(I.prod (fun x=>trueKernel n E.height x w))*(n:ℚ)^(I.card+1)=
      α^I.card*β*PaperPattern.kernels n E.height X [label p] := by
    rw [label_id,cols,div_pow,pow_succ]
    change _=α^I.card*β*I.prod (fun x=>trueKernel n E.height x w)
    field_simp
  have eq : defect E α β (trueKernel n E.height) I w=
      |(n:ℚ)^(I.card+1)*V-α^I.card*β*PaperPattern.kernels n E.height X [label p]| := by
    rw [defect,evt,←scaled,←abs_of_nonneg (pow_nonneg nr.le (I.card+1)) (a:=((n:ℚ)^(I.card+1)))]
    rw [←abs_mul,sub_mul,mul_comm V,abs_of_nonneg (pow_nonneg nr.le _)]
  apply le_trans _ (le_max_right _ _)
  rw [eq]
  rw [len] at physical
  exact physical.trans (gap_mono E.height_pos (by omega))

def regularGap {n : ℕ} (E : Experiment n) (α β : ℚ) (i : SecondGraph.Dir (R n)) (c : ℤ) : ℚ :=
  let a:=commonAxis i c
  let hb:=MomentVacancy.heavyB (R n)
  let A:=reflectedPairs (grid n) hb a
  let expected:=(α/n)^2*(1-SharedProbe.referenceOccupancy n hb a α β (trueKernel n E.height))
  retained (angleSet n) A (fun e f=>|SharedProbe.observed E.atoms E.law.mass E.first E.second hb a e.2 f.2-expected|)/(n:ℚ)^2

/-- The explicit rate for the actual shared-vacancy partial second moment.
The first term comes from the at-most-four-site joint estimate; the last
term comes from unintended incidences and repeated marked endpoints. -/
theorem shared_rate_of_column {n : ℕ} (E : Experiment n) (α β ε : ℚ) (rank : 4≤R n) (cap : ℕ) (three : 3≤cap)
    (hs : 0≤E.threshold) (αp : 0≤α ∧ α≤1) (βp : 0≤β ∧ β≤1) (εp : 0≤ε ∧ ε≤1)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true)
    (column : OneColumnBound E α β) (i : SecondGraph.Dir (R n)) (c : ℤ) :
    ((regularGap E α β i c:ℚ):ℝ) ≤
      2*max ((ε*α^2:ℚ):ℝ) (gapAtOrder n E.height 4)+
      (24+16*((angleSet n).card:ℝ))*(4*(W E.height:ℝ))^4/(n:ℝ) := by
  let U:=4*W E.height
  have pe:=E.height_pos
  have u1 : 1≤U := by
    have base : (1:ℚ)≤1+E.height:=by linarith only [pe]
    have more : 1≤(1+E.height)^4 :=one_le_pow₀ base
    dsimp [U,W];linarith only [more]
  have ker (p q) : 0≤trueKernel n E.height p q ∧ trueKernel n E.height p q≤U := by
    have bd:=RegularDensity.pair_bounds n E.height pe (point p) (point q)
    have hi : E.height^4≤(1+E.height)^4 := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact ⟨bd.1,bd.2.trans (hi.trans (by dsimp [U,W]; linarith only [pow_nonneg (by linarith only [pe] : 0≤1+E.height) 4]))⟩
  have a := actual_two_partner_vacancy E α β ε U cap three hs αp βp εp u1 le_rfl law support _ ker
    (any_direction_ordinary (by omega) E.height) i c
  change regularGap E α β i c≤_ at a
  have b := four_site_rate E α β ε rank column
  have rr := (Rat.cast_le (K:=ℝ)).mpr a
  dsimp only [U] at rr
  push_cast at rr
  apply rr.trans
  apply add_le_add (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2))
  dsimp [W]
  push_cast
  rfl

end
end NoFourCircle.ThirdLayer.PopulationTransfer
