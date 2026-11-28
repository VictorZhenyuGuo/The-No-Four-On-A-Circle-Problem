import NoFourOnACircleV3_3_HostThirdCancellation
import NoFourOnACircleV3_2_SpecialLineMean

/-! # Special host responses with actual vacancy compensation -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open HostKernel HostRecords LineRecords LineMarkCalculus CyclicProjection
noncomputable section

theorem full_mark_mean (D : Data) (hh : 2 < D.H) (d p : ThirdLayer.Site) (hp : p∈D.sites) :
    expectation (D.model.line d p) (D.α*D.model.lambda d p) (D.β*D.model.lambda d p)
      (D.model.K d) (response (D.model.K d p))=1 :=
  response_mean _ _ _ _ _ (model_stochastic D hh d p (model_self D d p hp)).1
    (fun _ hu => (model_stochastic D hh d p hu).1) (fun _ hu => (model_stochastic D hh d p hu).2)

theorem maximal_diagonal (D : Data) (hh : 2 < D.H) (d p u : ThirdLayer.Site) (hp : p∈D.sites) :
    1≤D.model.K d p p ∧ D.model.K d p u≤D.model.K d p p := by
  by_cases sp : special d=true
  · let L := line D.n D.host (point d) (point p)
    let N := L.length
    let l := halfBand N D.H
    have pp : point p∈L := (model_line_point D d p p).mp (model_self D d p hp)
    have np : 0<N := List.length_pos_of_mem pp
    have hi := List.idxOf_lt_length_of_mem pp
    have sep := halfBand_separated N np D.H hh
    have wp : (0:ℚ)<width l := by unfold width; positivity
    have sz : width l≤(N:ℚ) := by
      have k : 2*l+1≤N := by omega
      unfold width
      exact_mod_cast k
    have val : D.model.K d p p=(N:ℚ)/width l := by
      change (if special d then kernel D.n D.host D.H (point d) (point p) (point p) else 1)=_
      rw [if_pos sp]
      unfold kernel rankKernel
      rw [if_pos ⟨pp,pp⟩]
      unfold Kline atomNumerator residueIndicator
      rw [manuscript_kernel_indicator _ np _ hh hi hi]
      simp [N,l,L]
    rw [val]
    refine ⟨(one_le_div wp).mpr sz, ?_⟩
    change (if special d then kernel D.n D.host D.H (point d) (point p) (point u) else 1)≤_
    rw [if_pos sp]
    unfold kernel rankKernel
    split
    next on =>
      unfold Kline atomNumerator residueIndicator
      rw [manuscript_kernel_indicator _ np _ hh hi (List.idxOf_lt_length_of_mem on.2)]
      split <;> simp [N,l,L]
      positivity
    next => positivity
  · simp [Model.K,sp]

theorem survival_bounds (D : Data) (trial : ∀a, D.occupancy a≤1) (p u : ThirdLayer.Site) :
    0≤survive D.model p u ∧ survive D.model p u≤1 := by
  unfold survive
  split
  · norm_num
  · let a := ProbeGraph.axisOf p u
    let x := 1-D.occupancy a
    let den := max x (D.prefactor*D.projected a)
    have v : 0≤x := sub_nonneg.mpr (trial a)
    have g : x≤den := le_max_left ..
    change 0≤1/den*x ∧ 1/den*x≤1
    by_cases z : den=0
    · simp [z]
    · have pos := lt_of_le_of_ne (v.trans g) (Ne.symm z)
      have eq : 1/den*x=x/den := by ring
      rw [eq]
      exact ⟨div_nonneg v pos.le,(div_le_one pos).mpr g⟩

private theorem gate_loss (g : ThirdLayer.Site→ℚ) (valid : ∀u,0≤g u ∧ g u≤1)
    (r : Record ThirdLayer.Site) :
    0≤gates g r ∧ gates g r≤1 ∧ 1-gates g r≤marks (fun u=>1-g u) r := by
  cases r with
  | empty => simp [gates,marks]
  | first u | second u => simp [gates,marks,(valid u).1,(valid u).2]
  | both u v => exact ⟨mul_nonneg (valid u).1 (valid v).1,
      (mul_le_mul (valid u).2 (valid v).2 (valid v).1 zero_le_one).trans_eq (one_mul 1), by
      dsimp [gates,marks]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (valid u).2) (sub_nonneg.mpr (valid v).2)]⟩

theorem unforced_bounds (D : Data) (hh : 2 < D.H) (trial : ∀a,D.occupancy a≤1)
    (d p : ThirdLayer.Site) (sp : special d=true) (hp : p∈D.sites) (r : Record ThirdLayer.Site) :
    let m:=D.model; let k:=m.K d p; let g:=survive m p
    0≤m.response d p r true none ∧ m.response d p r true none≤response k r ∧
    response k r≤m.response d p r true none+response k r*marks (fun u=>1-g u) r+D.H*marks (diagonalHit p) r := by
  intro m k g
  have h := trim_bounds p k D.H (by linarith only [hh]) (model_kernel_bounds D hh d p)
    ⟨(maximal_diagonal D hh d p p hp).1,fun u=>(maximal_diagonal D hh d p u hp).2⟩ r
  have t := gate_loss g (survival_bounds D trial p) r
  have x : 0≤response k r := h.1.trans h.2.1
  rw [special_unforced m d p sp]
  change 0≤trimmed p k r*gates g r ∧ _
  refine ⟨mul_nonneg h.1 t.1,(mul_le_of_le_one_right h.1 t.2.1).trans h.2.1,?_⟩
  have f := mul_le_mul_of_nonneg_left t.2.2 x
  have z := mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr t.2.1)
  change response k r≤trimmed p k r*gates g r+_+_
  nlinarith only [h.2.2,f,z]

end
end NoFourCircle.HostThird
