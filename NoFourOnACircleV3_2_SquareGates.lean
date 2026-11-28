import NoFourOnACircleV3_2_ModelOccupancy
import NoFourOnACircleV3_2_GatedRecordCost

/-! # Identifying the independent gates with the square's actual axis table -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open AxisAssignments AxisAssignments.AllLine FirstDirections FirstSource FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid PaperPattern
open MomentVacancy LocalProbeLoss
open scoped BigOperators
noncomputable section

theorem chord_table {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ) :
    let a:=commonAxis i s
    let d:=point (direction (R n) i)
    ∑g∈physicalBase n a,chordWeight n E.H E.α E.β (fun _=>d) a g=(model E).occupancy a := by
  intro a d
  let X:=physicalBase n a
  let f:=fun g : Chord=>(point g.1,point g.2)
  let g:=fun z : RootPair=>kernels n E.H [z.1] [z.2]
  have im : X.image f=(pairs n d s).toFinset := physical_pairs i s
  have inj : Function.Injective f:=fun _ _ h=>Prod.ext (point_inj (congrArg Prod.fst h)) (point_inj (congrArg Prod.snd h))
  have one (v) (hv : v∈X) : SecondAxisClipping.own n E.H d (point v.2,point v.1)=g (f v) := by
    have h:=Finset.mem_image_of_mem f hv
    rw [im] at h
    exact (singleton_kernel E.window.positiveR i s E.H (List.mem_toFinset.mp h)).symm
  have total : (∑v∈X,SecondAxisClipping.own n E.H d (point v.2,point v.1))=sumF (pairs n d s) (SecondAxisClipping.own n E.H d) := by
    rw [Finset.sum_congr rfl one]
    calc _ = ∑v∈X.image f,g v := (Finset.sum_image (fun _ _ _ _ h=>inj h)).symm
         _ = _ := by rw [im];exact total_singletons E.window.positiveR E.H i s
  change (∑v∈X,E.α*E.β*SecondAxisClipping.own n E.H d (point v.2,point v.1)/(n:ℚ)^2)=_
  simp only [div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum,total]
  rw [show a=commonAxis i s from rfl,model_occupancy]
  unfold MomentVacancy.density
  ring

theorem gates_are_table {c n} (E : Construction c n) (A : Finset Axis)
    (i : Axis→SecondGraph.Dir (R n)) (s : Axis→ℤ) (ok : ∀a∈A,a=commonAxis (i a) (s a)) :
    FrozenLine.refVacancies E (fun a=>point (direction (R n) (i a))) A =
    ∏a∈A,(1-(model E).occupancy a) := by
  unfold FrozenLine.refVacancies
  apply Finset.prod_congr rfl
  intro a ha
  congr 1
  have p:=chord_table E (i a) (s a)
  dsimp only at p
  rw [←ok a ha] at p
  exact p

theorem occupancy_bound {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) :
    0≤(model E).occupancy (commonAxis i s) ∧
    (model E).occupancy (commonAxis i s)≤E.α*E.β*(1+3*E.H/(n:ℚ)) := by
  let d:=point (direction (R n) i)
  let f:=SecondAxisClipping.own n E.H d
  have np : (0:ℚ)<n := by exact_mod_cast E.positive
  have nn : 0≤sumF (pairs n d s) f := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
    exact (SecondAxisClipping.own_valid n E.H E.width d a).1
  have cap : sumF (pairs n d s) f ≤ (n:ℚ)^2+3*n*E.H := by
    by_cases sp : d∈four
    · obtain ⟨e,_,eq⟩:=List.mem_map.mp sp
      have k:=SpecialRanks.special_capacity n e s E.width
      rw [eq] at k
      have feq : f=(fun a=>gridKernel n E.H a.1 d a.2) := by funext z;exact if_pos sp
      rw [feq];exact k
    · have hd : d∈dirs (R n) := List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
      have cap:=ReflectionCount.board_cap n d s (dirs_nonzero d hd)
      have realCap : ((pairs n d s).length:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (by simpa only [sq] using cap : (pairs n d s).length≤n^2)
      have feq : f=(fun _=>1) := by funext z;exact if_neg sp
      have id : sumF (pairs n d s) f=((pairs n d s).length:ℚ) := by simp [sumF,feq]
      rw [id]
      exact realCap.trans (le_add_of_nonneg_right (by positivity [E.width]))
  rw [model_occupancy]
  constructor
  · exact mul_nonneg (mul_nonneg α.1 β.1) (div_nonneg nn (sq_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg α.1 β.1)
    apply (div_le_div_of_nonneg_right cap (sq_nonneg _)).trans_eq
    field_simp

/-- Every unexposed reference vacancy can be discarded in an absolute
bound on a signed exceptional branch, including axes shared by the roots. -/
theorem gates_contract {c n} (E : Construction c n) (A : Finset Axis)
    (i : Axis→SecondGraph.Dir (R n)) (s : Axis→ℤ) (ok : ∀a∈A,a=commonAxis (i a) (s a))
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (width : 3*E.H≤(n:ℚ)) :
    |FrozenLine.refVacancies E (fun a=>point (direction (R n) (i a))) A|≤1 := by
  rw [gates_are_table E A i s ok,Finset.abs_prod]
  apply Finset.prod_le_one
  · intro a _;exact abs_nonneg _
  intro a ha
  rw [ok a ha]
  have b:=occupancy_bound E (i a) (s a) α β
  have np : (0:ℚ)<n:=by exact_mod_cast E.positive
  have sl : 3*E.H/(n:ℚ)≤1 := (div_le_one np).mpr width
  have base : 0≤1+3*E.H/(n:ℚ) := by positivity [E.width]
  have prod : E.α*E.β≤1 := (mul_le_mul α.2 β.2 β.1 zero_le_one).trans_eq (mul_one _)
  have cap:=b.2.trans (mul_le_of_le_one_left base prod)
  exact abs_le.mpr ⟨by linarith only [cap,sl],by linarith only [b.1]⟩

end
end NoFourCircle.ThirdLayer.SquareReference
