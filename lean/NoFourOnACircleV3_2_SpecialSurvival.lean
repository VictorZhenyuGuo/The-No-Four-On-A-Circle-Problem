import NoFourOnACircleV3_2_ReferenceKernelRows
import NoFourOnACircleV3_2_LineMarkCalculus

/-! # Exact vacancy compensation with the root itself omitted from the marks -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstLineGraph FirstDirections PaperScale
open RootTestGeometry AxisAssignments.AllLine FrozenLine MergedRootLines CyclicProjection LineRecords LineMarkCalculus
open scoped BigOperators
noncomputable section

def survive (m : Model) (p u : Site) : ℚ := if u=p then 1 else m.compensate (ProbeGraph.axisOf p u)*(1-m.occupancy (ProbeGraph.axisOf p u))

theorem survival_bounds {c n} (E : Construction c n) (trial:∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) (p u : Site) :
    0≤survive (model E) p u ∧ survive (model E) p u≤1 :=by
  unfold survive;split
  · norm_num
  · let a:=ProbeGraph.axisOf p u
    let x:=1-(model E).occupancy a
    let den:=max x (projected E a/2)
    have v:0≤x:=sub_nonneg.mpr (trial a).2
    have g:x≤den:=le_max_left ..
    change 0≤1/den*x ∧ 1/den*x≤1
    by_cases z:den=0
    · simp [z]
    · have pos:=lt_of_le_of_ne (v.trans g) (Ne.symm z)
      have eq:1/den*x=x/den:=by ring
      rw [eq];exact ⟨div_nonneg v pos.le,(div_le_one pos).mpr g⟩

def trimmed (p:Site) (k:Site→ℚ) : Record Site→ℚ
  | .empty=>1 | .first u | .second u=>if u=p then 1 else k u
  | .both u v=>if u=p then if v=p then 1 else k v else if v=p then k u else (k u+k v)/2

def gates (g:Site→ℚ) : Record Site→ℚ | .empty=>1 | .first u | .second u=>g u | .both u v=>g u*g v

def diagonalHit (p : Site) (u : Site):ℚ:=if u=p then 1 else 0

def occurrences' : Record Site→List (Bool×Site) | .empty=>[] | .first u=>[(false,u)] | .second u=>[(true,u)] | .both u v=>[(false,u),(true,v)]

theorem special_eq (m:Model) (d p:Site) (sp:special d=true) (r:Record Site) (b:Option Bool) :
    m.response d p r true b=trimmed p (m.K d p) r * Nibble.product (((occurrences' r).filter (fun u=>decide (u.2≠p))).map (fun u=>
      m.compensate (ProbeGraph.axisOf p u.2)*(if some u.1≠b then 1-m.occupancy (ProbeGraph.axisOf p u.2) else 1))) :=by
  let xs:=(occurrences' r).filter (fun u=>decide (u.2≠p))
  have raw : m.response d p r true b=(if special d && !xs.isEmpty then FractionalClipping.total xs (fun v=>m.K d p v.2)/(xs.length:ℚ) else 1)*
      Nibble.product (xs.map (fun u=>(if special d then m.compensate (ProbeGraph.axisOf p u.2) else 1)*(if true && decide (some u.1≠b) then 1-m.occupancy (ProbeGraph.axisOf p u.2) else 1))) :=by cases r <;> rfl
  rw [raw];simp only [sp,Bool.true_and,if_true,decide_eq_true_eq]
  congr 1
  cases r with
  | empty=>rfl
  | first u | second u=>by_cases h:u=p <;> simp [xs,occurrences',trimmed,h,FractionalClipping.total]
  | both u v=>by_cases h:u=p <;> by_cases k:v=p <;> simp [xs,occurrences',trimmed,h,k,FractionalClipping.total]

theorem special_unforced (m:Model) (d p:Site) (sp:special d=true) (r:Record Site) :
    m.response d p r true none=trimmed p (m.K d p) r*gates (survive m p) r :=by
  rw [special_eq m d p sp r];congr 1
  cases r with
  | empty=>rfl
  | first u | second u=>by_cases h:u=p <;> simp [occurrences',gates,survive,h,Nibble.product]
  | both u v=>by_cases h:u=p <;> by_cases k:v=p <;> simp [occurrences',gates,survive,h,k,Nibble.product]

theorem trim_bounds (p : Site) (k:Site→ℚ) (H:ℚ) (_h1:1≤H) (k0:∀u,0≤k u ∧ k u≤H)
    (diag:1≤k p ∧ ∀u,k u≤k p) (r:Record Site) :
    0≤trimmed p k r ∧ trimmed p k r≤response k r ∧ response k r≤trimmed p k r+H*marks (diagonalHit p) r :=by
  cases r with
  | empty=>simp [trimmed,response,marks]
  | first u | second u=>by_cases h:u=p <;> simp [trimmed,response,marks,diagonalHit,h] <;> (repeat' constructor) <;> linarith only [(k0 p).1,(k0 p).2,(k0 u).1,diag.1]
  | both u v=>by_cases h:u=p <;> by_cases w:v=p <;> simp [trimmed,response,marks,diagonalHit,h,w] <;> (repeat' constructor) <;> linarith only [(k0 p).1,(k0 p).2,(k0 u).1,(k0 v).1,(k0 u).2,(k0 v).2,diag.1,diag.2 u,diag.2 v]

theorem kernel_bounds_all {c n} (E : Construction c n) (d p u : Site) : 0≤(model E).K d p u ∧ (model E).K d p u≤E.H :=by
  unfold Model.K;split
  · exact grid_kernel_bounds _ E.width ..
  · exact ⟨by norm_num,by linarith only [E.width]⟩

private theorem gate_loss (g:Site→ℚ) (valid:∀u,0≤g u ∧ g u≤1) (r:Record Site) :
    0≤gates g r ∧ gates g r≤1 ∧ 1-gates g r≤marks (fun u=>1-g u) r :=by
  cases r with
  | empty=>simp [gates,marks]
  | first u | second u=>simp [gates,marks,(valid u).1,(valid u).2]
  | both u v=>exact ⟨mul_nonneg (valid u).1 (valid v).1,(mul_le_mul (valid u).2 (valid v).2 (valid v).1 zero_le_one).trans_eq (one_mul 1),by dsimp [gates,marks];nlinarith only [mul_nonneg (sub_nonneg.mpr (valid u).2) (sub_nonneg.mpr (valid v).2)]⟩

/-- The pointwise charge has two distinct sources: each removed root mark costs H,
and each nonfixed mark is charged its own lost vacancy times the full activity. -/
theorem unforced_bounds {c n} (E : Construction c n) (trial:∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (d p : Site) (sp:special d=true) (hp:p∈grid n) (r:Record Site) :
    let m:=model E;let k:=m.K d p;let g:=survive m p
    0≤m.response d p r true none ∧ m.response d p r true none≤response k r ∧
    response k r≤m.response d p r true none+response k r*marks (fun u=>1-g u) r+E.H*marks (diagonalHit p) r :=by
  intro m k g
  have h:=trim_bounds p k E.H (by linarith only [E.width]) (kernel_bounds_all E d p)
    ⟨(maximal_diagonal E d p p hp).1,fun u=>(maximal_diagonal E d p u hp).2⟩ r
  have t:=gate_loss g (survival_bounds E trial p) r
  have x:0≤response k r:=h.1.trans h.2.1
  rw [special_unforced m d p sp];change 0≤trimmed p k r*gates g r ∧ _
  refine ⟨mul_nonneg h.1 t.1,(mul_le_of_le_one_right h.1 t.2.1).trans h.2.1,?_⟩
  have f:=mul_le_mul_of_nonneg_left t.2.2 x
  have z:=mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr t.2.1)
  change response k r≤trimmed p k r*gates g r+_+_;nlinarith only [h.2.2,f,z]

end
end NoFourCircle.ThirdLayer.SquareReference
