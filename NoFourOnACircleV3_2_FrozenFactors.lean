import NoFourOnACircleV3_2_SamplerWeights
import NoFourOnACircleV3_2_FirstAverage
import NoFourOnACircleV3_2_GridClipping

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern JointPattern.Grid OldHistoryClipping
noncomputable section
attribute [local instance] Classical.propDecidable

def four : List GridPoint := ([(.row),(.column),(.rising),(.falling)] : List JointPattern.Grid.Dir).map dir
def free (d : GridPoint) := four.filter (fun e=>decide (e≠d))
def dirFactor {n : ℕ} (old : Finset (Site n)) (H : ℚ) (p : Site n) (e : GridPoint) :=
  rootFactor H old p (e.x,e.y)

def frame {r : ℕ} (rp : 1≤r) (d : GridPoint) (hd : d∈dirs r) : FreeDirections d := by
  refine ⟨free d,dirs_nonzero d hd, List.length_filter_le .., ?_,?_,?_⟩
  · exact (show four.Pairwise AxisAssignments.nonparallel by decide).sublist List.filter_sublist
  · intro e he
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp (List.mem_filter.mp he).1
    exact dir_nonzero a
  · intro e he
    have ne := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨u,hu,rfl⟩:= List.mem_map.mp hd
    obtain ⟨v,hv,eq⟩:= List.mem_map.mp (dirs_special rp a)
    rw [←eq]
    apply sub_ne_zero.mpr
    exact FirstDirections.nonparallel (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)
      (fun h=>ne (eq ▸ congrArg point h.symm))

theorem factor_moment {n : ℕ} (old : Finset (Site n)) (o : List GridPoint) (image : old.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds)
    (p : Site n) (e : GridPoint) (he : e∈four) (H : ℚ) (u : GridPoint) :
    dirFactor old H p e=1+lineMoment n (fun r=>gridKernel n H r.1) o (label p,u) e := by
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp he
  have t:=factor_poly old _ image ds legal H p a (sp a)
  rw [show dirFactor old H p (dir a)=rootFactor H old p (vector a) from rfl,t]
  congr 1
  let L:=lineSites n (dir a) (label p)
  let A:=fun x : GridPoint=>gridKernel n H (label p) (dir a) x-1
  have hd : L.Nodup:=(gridRows_nodup n 0 n).sublist List.filter_sublist
  have eq (x) : (if x=label p then 0 else A x)*event o.toFinset {x}
      = if x≠label p then A x*occurs [x] o else 0 := by
    by_cases p1 : x=label p <;> by_cases p2 : x∈o <;> simp [p1,p2,event,occurs]
  change (∑x∈L.toFinset, (if x=label p then 0 else A x)*event o.toFinset {x}) = _
  simp_rw [eq]
  rw [List.sum_toFinset _ hd]
  change _ = ((L.filter (fun x=>decide (x≠label p))).map (fun x=>A x*occurs [x] o)).sum
  generalize L=rs
  induction rs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x=label p <;> simp [h] at ih ⊢ <;> exact ih

private theorem products_join (f : GridPoint→ℚ) (xs ys : List GridPoint) :
    products f (xs++ys)=products f xs*products f ys := by
  induction xs with
  | nil => simp [products]
  | cons a xs ih => simp [products,ih,mul_assoc]

theorem divide_direction (d : GridPoint) (f : GridPoint→ℚ) :
    products f four=(if d∈four then f d else 1)*products f (free d) := by
  let a := dir FourDirectionLaw.SpecialDirection.row
  let b := dir FourDirectionLaw.SpecialDirection.column
  let c := dir FourDirectionLaw.SpecialDirection.rising
  let z := dir FourDirectionLaw.SpecialDirection.falling
  change products f [a,b,c,z]=(_)*(products f ([a,b,c,z].filter _))
  by_cases aa : d=a
  · subst d; simp (config:={decide:=true}) [four,products,a,b,c,z,dir]
  by_cases bb : d=b
  · subst d; simp (config:={decide:=true}) [four,products,a,b,c,z,dir];ring
  by_cases cc : d=c
  · subst d; simp (config:={decide:=true}) [four,products,a,b,c,z,dir];ring
  by_cases zz : d=z
  · subst d; simp (config:={decide:=true}) [four,products,a,b,c,z,dir];ring
  have none : d∉four := by
    change d∉[a,b,c,z]
    simpa using ⟨aa,bb,cc,zz⟩
  simp [none,Ne.symm aa,Ne.symm bb,Ne.symm cc,Ne.symm zz]

theorem factored_root {n : ℕ} (old : Finset (Site n)) (o : List GridPoint) (image : old.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds)
    (p : Site n) (d : GridPoint) (H : ℚ) (u : GridPoint) :
    rootWeight H old p=(if d∈four then dirFactor old H p d else 1)*
      products (fun e=>1+lineMoment n (fun r=>gridKernel n H r.1) o (label p,u) e) (free d) := by
  change products (dirFactor old H p) four=_
  rw [divide_direction]
  congr 1
  have agree (fs : List GridPoint) (sub : ∀e∈fs,e∈four) :
      products (dirFactor old H p) fs = products (fun e=>1+lineMoment n (fun r=>gridKernel n H r.1) o (label p,u) e) fs := by
    induction fs with
    | nil => rfl
    | cons e es ih =>
      exact congrArg₂ (·*·) (factor_moment old o image ds legal sp p e (sub _ (.head _)) H u)
        (ih (fun x hx=>sub x (List.mem_cons_of_mem _ hx)))
  exact agree _ (fun e he=>(List.mem_filter.mp he).1)
end
end NoFourCircle.SecondGraph
