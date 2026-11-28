import NoFourOnACircleV3_2_SquareGates

/-! # The full square's special projection dominates its occupied-chord table -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open AxisAssignments AxisAssignments.AllLine FirstDirections FirstSource FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid PaperPattern
open MomentVacancy LocalProbeLoss PaperPattern.Rejection
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem grid_inside {n : ℕ} (p : GridPoint) (h : p∈squarePoints n) : loc p∈grid n := by
  obtain ⟨q,rfl⟩:=(board_label n p).1 h
  let z := (finProdFinEquiv.symm q : Fin n × Fin n)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z.1.val,Finset.mem_range.mpr z.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨z.2.val,Finset.mem_range.mpr z.2.isLt,rfl⟩⟩

theorem partner_lower {c n} (E : Construction c n) (d p q : GridPoint) (nz : d.x≠0 ∨ d.y≠0)
    (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) :
    E.α*E.β*gridKernel n E.H p d q≤partnerDensity E d p q := by
  let L:=lineSites n d p
  let frac:=(L.length:ℚ)/n
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have frac0 : 0≤frac := by dsimp [frac];positivity
  have frac1 : frac≤1 := (div_le_one nn).mpr (by exact_mod_cast line_choice_count p d nz)
  have ab0:=mul_nonneg a.1 b.1
  have ab1:=mul_le_of_le_one_right a.1 b.2
  have ab2:=mul_le_of_le_one_left b.1 a.2
  have coef : E.α*E.β≤E.α+E.β-E.α*E.β*frac := by
    linarith only [ab1,ab2,mul_le_of_le_one_right ab0 frac1]
  have J : 0≤(L.map (fun v=>gridKernel n E.H p d v*gridKernel n E.H v d q)).sum/(L.length:ℚ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply List.sum_nonneg;intro z hz
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hz
    exact mul_nonneg (grid_kernel_bounds n E.width p d v).1 (grid_kernel_bounds n E.width v d q).1
  exact (mul_le_mul_of_nonneg_right coef (grid_kernel_bounds n E.width p d q).1).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ab0 frac0) J))

private def lineContribution {c n} (E : Construction c n) (a : Axis) (e : JointPattern.Grid.Dir) (p : ThirdLayer.Site) :=
  ((lineSites n (dir e) (point p)).map (fun q=>if Pools.axis (dir e) (Pools.polar (dir e) (point p) q)=a
    then partnerDensity E (dir e) (point p) q else 0)).sum

theorem projection_dominates {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ)
    (e : JointPattern.Grid.Dir) (eq : point (direction (R n) i)=dir e)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) :
    (model E).occupancy (commonAxis i s)≤projected E (commonAxis i s) := by
  let a:=commonAxis i s
  let E₄ : List JointPattern.Grid.Dir := [.row,.column,.rising,.falling]
  let block:=fun e=>∑p∈grid n,lineContribution E a e p
  let d:=dir e
  let P:=(pairs n d s).toFinset
  let f:=fun z : RootPair=>loc z.1
  have nz (e : JointPattern.Grid.Dir) : (dir e).x≠0 ∨ (dir e).y≠0 := by cases e <;> decide
  have fpos e p q : 0≤partnerDensity E (dir e) p q :=
    (mul_nonneg (mul_nonneg α.1 β.1) (grid_kernel_bounds n E.width p (dir e) q).1).trans
      (partner_lower E _ p q (nz e) α β)
  have termpos e p q : 0≤(if Pools.axis (dir e) (Pools.polar (dir e) p q)=a then partnerDensity E (dir e) p q else 0) := by
    split <;> first | exact fpos .. | exact le_rfl
  have allpos e p (z) (hz : z∈(lineSites n (dir e) (point p)).map
      (fun q=>if Pools.axis (dir e) (Pools.polar (dir e) (point p) q)=a then partnerDensity E (dir e) (point p) q else 0)) : 0≤z := by
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hz;exact termpos e (point p) q
  have non e p : 0≤lineContribution E a e p:=List.sum_nonneg (allpos e p)
  have bpos e : 0≤block e:=Finset.sum_nonneg (fun p _=>non e p)
  have all : block e≤(E₄.map block).sum := by
    apply List.single_le_sum (fun z hz=>by obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;exact bpos j)
    exact List.mem_map_of_mem (f:=block) (by cases e <;> simp [E₄])
  have reflected {u v} (h : Reflected d s u v) : Reflected d s v u := by
    obtain ⟨l,b⟩:=h;exact ⟨by unfold parallel at *;linarith,by linarith⟩
  have inj : Set.InjOn f (P:Set RootPair) := by
    intro x hx y hy feq
    have ax:=reflected (ReflectionCount.pair_mem (List.mem_toFinset.mp hx)).2.2.2
    have ay:=reflected (ReflectionCount.pair_mem (List.mem_toFinset.mp hy)).2.2.2
    have same : x.1=y.1:=congrArg point feq
    exact Prod.ext same (reflection_unique (nz e) (same ▸ax) ay)
  have inside : P.image f⊆grid n := by
    intro p hp;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact grid_inside x.1 (ReflectionCount.pair_mem (List.mem_toFinset.mp hx)).1
  have each (x : RootPair) (hx : x∈P) : E.α*E.β*gridKernel n E.H x.1 d x.2≤lineContribution E a e (f x) := by
    have h:=ReflectionCount.pair_mem (List.mem_toFinset.mp hx)
    have chord:=reflected h.2.2.2
    have hq : x.2∈lineSites n d x.1:=List.mem_filter.mpr ⟨h.2.1,decide_eq_true chord.1⟩
    have off : Pools.polar d x.1 x.2=s:=h.2.2.2.2
    have key : Pools.axis d (Pools.polar d x.1 x.2)=a := by rw [off];exact congrArg (fun t=>Pools.axis t s) eq.symm
    apply (partner_lower E d x.1 x.2 (nz e) α β).trans
    apply List.single_le_sum (allpos e (f x))
    have mem:=List.mem_map_of_mem (f:=fun q=>if Pools.axis d (Pools.polar d x.1 q)=a then partnerDensity E d x.1 q else 0) hq
    simpa only [if_pos key] using mem
  have sumBound : (∑x∈P,E.α*E.β*gridKernel n E.H x.1 d x.2)≤(E₄.map block).sum := by
    calc
      _ ≤ ∑x∈P,lineContribution E a e (f x) := Finset.sum_le_sum each
      _ = ∑p∈P.image f,lineContribution E a e p := (Finset.sum_image (fun _ hx _ hy h=>inj hx hy h)).symm
      _ ≤ block e := Finset.sum_le_sum_of_subset_of_nonneg inside (fun p _ _=>non e p)
      _ ≤ _ := all
  rw [←Finset.mul_sum] at sumBound
  have special : d∈four := by apply List.mem_map.mpr;exact ⟨e,by cases e <;> decide,rfl⟩
  have own : SecondAxisClipping.own n E.H d=(fun x=>gridKernel n E.H x.1 d x.2) := by funext x;exact if_pos special
  have table:=List.sum_toFinset (fun x : RootPair=>gridKernel n E.H x.1 d x.2) (ReflectionCount.nodup n d s)
  change (∑x∈P,gridKernel n E.H x.1 d x.2)=_ at table
  rw [table] at sumBound
  rw [model_occupancy,eq]
  change E.α*E.β*(sumF (pairs n d s) (SecondAxisClipping.own n E.H d)/(n:ℚ)^2)≤(E₄.map block).sum/(n:ℚ)^2
  rw [own,←mul_div_assoc]
  exact div_le_div_of_nonneg_right sumBound (sq_nonneg _)

end
end NoFourCircle.ThirdLayer.SquareReference
