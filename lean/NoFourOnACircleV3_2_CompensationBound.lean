import NoFourOnACircleV3_2_SquareProjection

/-! # Uniform bound on the square's compensation factors -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open AxisAssignments AxisAssignments.AllLine FirstDirections FirstSource FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid PaperPattern
open MomentVacancy LocalProbeLoss PaperPattern.Rejection
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem ordinary_norm {x y : ℤ} (fw : FirstDirections.forward (x,y)) (sp : point (x,y)∉four) :
    4≤ReflectionCount.norm (point (x,y)) := by
  change 4≤x.natAbs^2+y.natAbs^2
  by_contra! bad
  have h (a b : ℕ) (lt : a^2+b^2<4) : a≤1 := by nlinarith only [lt,sq_nonneg (b:ℤ),sq_nonneg ((a:ℤ)-2)]
  have ax:=h _ _ bad
  have ay:=h _ _ (Nat.add_comm .. ▸bad)
  have bx : |x|≤1 := by rw [←Int.natCast_natAbs];exact_mod_cast ax
  have by' : |y|≤1 := by rw [←Int.natCast_natAbs];exact_mod_cast ay
  obtain ⟨xl,xu⟩:=abs_le.mp bx
  obtain ⟨yl,yu⟩:=abs_le.mp by'
  change 0<x ∨ x=0 ∧ 0<y at fw
  interval_cases x <;> interval_cases y <;> first | exact sp (by decide) | norm_num at fw

/-- The full ordinary table, also for short exceptional boundary axes. -/
theorem ordinary_occupancy {c n} (E : Construction c n) (hn : 3≤n) (i : SecondGraph.Dir (R n)) (s : ℤ)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (sp : point (direction (R n) i)∉four) :
    (model E).occupancy (commonAxis i s)≤2/3 := by
  let d:=direction (R n) i
  have mem:= (Finset.mem_filter.mp (direction_mem (R n) i)).2
  have norm : 4≤ReflectionCount.norm (point d):=ordinary_norm mem.1 sp
  let v:=2*(n-1)/ReflectionCount.norm (point d)
  have small:= (Nat.mul_le_mul_left v norm).trans (Nat.div_mul_le_self (2*(n-1)) (ReflectionCount.norm (point d)))
  have three : 3*(v+1)≤2*n:=by omega
  have cap:=ReflectionCount.ordinary_pairs n (point d) s mem.2
  change _≤n*(v+1) at cap
  have num : 3*(pairs n (point d) s).length≤2*n^2 := by
    calc
      _ ≤ 3*(n*(v+1)) := Nat.mul_le_mul_left 3 cap
      _ = n*(3*(v+1)) := by ring
      _ ≤ n*(2*n) := Nat.mul_le_mul_left _ three
      _ = _ := by ring
  have feq : SecondAxisClipping.own n E.H (point d)=(fun _=>1) := by funext x;exact if_neg sp
  have ev : sumF (pairs n (point d) s) (SecondAxisClipping.own n E.H (point d))=((pairs n (point d) s).length:ℚ) := by simp [feq,sumF]
  have rat : (3:ℚ)*(pairs n (point d) s).length≤2*(n:ℚ)^2 := by exact_mod_cast num
  have np : (0:ℚ)<n:=by exact_mod_cast E.positive
  have prod : E.α*E.β≤1 := (mul_le_mul α.2 β.2 β.1 zero_le_one).trans_eq (mul_one _)
  rw [model_occupancy]
  unfold MomentVacancy.density
  rw [ev]
  apply (mul_le_of_le_one_left (by positivity) prod).trans
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  linarith only [rat]

/-- Any axis supporting a physical pair has an integer intercept and one
of the chosen primitive normals. Axes with empty support have zero load. -/
theorem represented {n} {a : Axis} (non : (physicalBase n a).Nonempty) :
    ∃(i : SecondGraph.Dir (R n)) (s : ℤ),a=commonAxis i s := by
  obtain ⟨g,hg⟩:=non
  have h:=(mem_pairs ..).mp hg
  obtain ⟨v,hv,par⟩:=List.any_eq_true.mp h.2.2.2.1
  obtain ⟨z,hz,he⟩:=List.mem_map.mp hv
  obtain ⟨i,hz'⟩:=List.mem_iff_get.mp hz
  have vd : point (direction (R n) i)=v:=(congrArg point hz').trans he
  let s:=Pools.polar v (point g.1) (point g.2)
  have P:=grid_point h.1
  have Q:=grid_point h.2.1
  have neq : point g.2≠point g.1 := fun eq=>h.2.2.1 (point_inj eq).symm
  have mem : (point g.1,point g.2)∈pairs n (point (direction (R n) i)) s := by
    apply List.mem_flatMap.mpr
    refine ⟨_,P,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨Q,decide_eq_true ⟨neq,?_⟩⟩,rfl⟩⟩
    rw [vd]
    exact ⟨by have ha:=of_decide_eq_true par;unfold parallel at *;linarith,rfl⟩
  have id:=(pair_character i s _ _ P Q).mp mem
  exact ⟨i,s,h.2.2.2.2.symm.trans id.2⟩

theorem compensate_uniform {c n} (E : Construction c n) (hn : 3≤n) (a : Axis)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) :
    0≤(model E).compensate a ∧ (model E).compensate a≤3 := by
  let t:=max (1-(model E).occupancy a) (projected E a/2)
  have xl : 1-(model E).occupancy a≤t:=le_max_left .. 
  have xr : projected E a/2≤t:=le_max_right ..
  have lower : 1/3≤t := by
    by_cases non : (physicalBase n a).Nonempty
    · obtain ⟨i,s,ha⟩:=represented non
      by_cases sp : point (direction (R n) i)∈four
      · obtain ⟨e,_,eq⟩:=List.mem_map.mp sp
        have z:=projection_dominates E i s e eq.symm α β
        rw [←ha] at z
        linarith only [z,xl,xr]
      · have z:=ordinary_occupancy E hn i s α β sp
        rw [←ha] at z
        linarith only [z,xl]
    · have empty:=Finset.not_nonempty_iff_eq_empty.mp non
      have occ : (model E).occupancy a=0 := by
        change (∑g∈physicalBase n a,_) = 0
        rw [empty,Finset.sum_empty]
      linarith only [occ,xl]
  have positive : 0<t:=by linarith only [lower]
  exact ⟨div_nonneg zero_le_one positive.le,(div_le_iff₀ positive).mpr (by linarith only [lower])⟩

end
end NoFourCircle.ThirdLayer.SquareReference
