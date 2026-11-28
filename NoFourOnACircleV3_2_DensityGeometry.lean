import NoFourOnACircleV3_2_ModelOccupancy
import NoFourOnACircleV3_2_WeightCaps
/-! # Ordinary-line and reflected-chord capacity for the actual square denominator -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open AxisAssignments RootTestVariance RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def prunedLine (n : ℕ) (d p : ThirdLayer.Site) :=
  ((grid n).toList.filter (aligned d p)).filter (fun u=>decide (u≠p))

theorem pruned_length {n : ℕ} (d p : ThirdLayer.Site) (hp : p∈grid n) (prim : Int.gcd d.1 d.2=1) :
    (prunedLine n d p).length*height d≤n := by
  obtain ⟨x,rfl⟩:=coords_cover hp
  let F:=FirstLineGraph.fiber d x
  let U:=prunedLine n d (coordinates x)
  have inc : U.toFinset⊆(F.erase x).image coordinates := by
    intro u hu
    obtain ⟨hu,ne⟩:=List.mem_filter.mp (List.mem_toFinset.mp hu)
    obtain ⟨on,align⟩:=List.mem_filter.mp hu
    obtain ⟨y,rfl⟩:=coords_cover (Finset.mem_toList.mp on)
    have diff : y≠x := fun z=>(of_decide_eq_true ne) (congrArg coordinates z)
    have same : intercept d y=intercept d x := by
      simp only [aligned,decide_eq_true_eq] at align
      dsimp [intercept];linarith only [align]
    exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨diff,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩⟩,rfl⟩
  have len : U.length≤F.card-1 := by
    have nd : U.Nodup := ((grid n).nodup_toList.filter _).filter _
    rw [←List.toFinset_card_of_nodup nd]
    have hit : x∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans_eq (Finset.card_erase_of_mem hit))
  have cap:=fiber_card d prim x
  change F.card≤(n-1)/height d+1 at cap
  exact (Nat.mul_le_mul_right _ (len.trans (Nat.sub_le_iff_le_add.mpr cap))).trans ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))

theorem pair_density_exact {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ) :
    (model E).pairDensity (commonAxis i s)=((pairs n (point (direction (R n) i)) s).length:ℚ)/(n:ℚ)^2 := by
  let d:=direction (R n) i
  let A:=reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i s)
  have same:=congrArg Finset.card (physical_pairs (n:=n) i s)
  have norm : A.card=(pairs n (point d) s).length := by
    rw [Finset.card_image_of_injOn] at same
    · simpa only [List.toFinset_card_of_nodup (ReflectionCount.nodup ..)] using same
    · intro x _ y _ xy
      change (point x.1,point x.2)=(point y.1,point y.2) at xy
      exact Prod.ext (point_inj (congrArg Prod.fst xy)) (point_inj (congrArg Prod.snd xy))
  change (A.card:ℚ)/(n:ℚ)^2=_
  rw [norm]

theorem pair_ratio {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ) :
    let d:=direction (R n) i
    (model E).pairDensity (commonAxis i s)≤min 1 (8/(height d:ℚ)^2) := by
  intro d
  have member:=direction_mem (R n) i
  have hr : height d≤R n :=(FirstDirections.mem_box ..).mp (Finset.mem_filter.mp member).1
  have nr : (1:ℝ)≤n :=by exact_mod_cast E.positive
  have bn : B n≤n := by exact_mod_cast E.window.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  have size : (height d)^2≤n :=
    (Nat.pow_le_pow_left hr _).trans ((by have:=E.window.rank;omega : (R n)^2≤B n).trans bn)
  have cap:=ReflectionCount.ordinary_capacity (point d) s (Finset.mem_filter.mp member).2.2 size
  rw [pair_density_exact]
  exact (div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast E.positive : (0:ℚ)<n))).mpr cap

/-- Identification with the actual Euclidean bisector is established for
every pair, including lines cut short by the edge of the square. -/
theorem axis_along {n : ℕ} (d p u : ThirdLayer.Site) (hd : d∈inventory (R n))
    (hp : p∈grid n) (hu : u∈grid n) (hne : p≠u) (al : aligned d p u=true) :
    ∃(i : SecondGraph.Dir (R n)) (s : ℤ),direction (R n) i=d ∧ ProbeGraph.axisOf p u=commonAxis i s := by
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp hd
  change direction (R n) i=d at eq
  subst d
  let d:=direction (R n) i
  obtain ⟨x,rfl⟩:=coords_cover hp
  obtain ⟨y,rfl⟩:=coords_cover hu
  have along : intercept d x=intercept d y := by
    simp only [aligned,decide_eq_true_eq] at al
    dsimp [intercept,d];linarith only [al]
  have nz : d.1≠0 ∨ d.2≠0 :=dirs_nonzero (point d) (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩ : point d∈dirs (R n))
  have ax : ProbeGraph.axisOf (coordinates x) (coordinates y)=commonAxis i (SecondGraph.polar d x y) := by
    funext z;apply propext;exact axis_equation d x y nz (fun g=>hne (congrArg coordinates g)) along z
  exact ⟨i,SecondGraph.polar d x y,rfl,ax⟩

theorem chord_ratio {c n} (E : Construction c n) (d p u : ThirdLayer.Site) (hd : d∈inventory (R n))
    (hp : p∈grid n) (hu : u∈grid n) (hne : p≠u) (al : aligned d p u=true) :
    (model E).pairDensity (ProbeGraph.axisOf p u)≤min 1 (8/(height d:ℚ)^2) := by
  obtain ⟨i,s,rfl,eq⟩:=axis_along d p u hd hp hu hne al
  rw [eq];exact pair_ratio E i _


end
end NoFourCircle.ThirdLayer.SquareReference
