import NoFourOnACircleV3_2_SingleRootFree
import NoFourOnACircleV3_2_AllOuterComparison

/-! # A single root with any selected ordinary obstructions -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

theorem root_is_crossing {r n p U V} (pg : p∈grid n) (k l : @Slots r p p U V) (distinct : k≠l)
    (F : Table n p p U V) (good : CleanDemands (demands n p p U V F)) : p∉desired (demands n p p U V F) := by
  have on (j : Slots p p U V) : point p∈carrier n p p U j.val:=by
    apply List.mem_toFinset.mpr;apply List.mem_filter.mpr;refine ⟨grid_point pg,?_⟩
    change aligned (direction r j.val.1) (pivot p p U j.val) p=true
    simp [pivot,aligned]
  exact good.freeIntersections k l distinct (point p) (on k) (on l)

/-- At a single root the extra query-axis premise of the two-root
comparison is discharged for the entire outer sum. The exceptional
positive tables are included in the stated numerical error. -/
theorem single_outer_comparison {c n p U V} (E : Construction c n) (law : PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (pg : p∈grid n) (k l : @Slots (R n) p p U V) (distinct : k≠l)
    (P : Table n p p U V) (clean : CleanDemands (demands n p p U V P))
    (Y : Finset (Table n p p U V)) (extend : ∀F∈Y,extendsRecord P F)
    (D : List (Index (R n))) (T : List (Selector (R n))) (roots : ∀s∈T,s.root=p)
    (covered : ∀s∈T,key s.root s.i∈merged p p U V)
    (i0 : Index (R n)) (Q : ℕ) (count : 2*D.length+T.length≤Q)
    (rank : 2*Fintype.card (Slots p p U V)+2*Q≤R n)
    (w : Table n p p U V→ℚ) (K : ℚ) (kp : 0≤K) (cap : ∀F∈Y,|w F|≤K) :
    let r:=demands n p p U V;let m:=Fintype.card (Slots p p U V);let s:=prescribed (r P)
    let d:=(SecondGeometry.directions (R n)).card
    ((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (tableAxes F p D)-
      tableLaw E F*signedLeaves F (modelVacancies E) T (tableAxes F p D))|:ℚ):ℝ)≤
      ((K:ℝ)*2^T.length)*outerFactor n E.H m s d Q/(n:ℝ)^s := by
  apply all_outer_comparison E law ai bi small hh trial P clean Y extend _ T
    (fun s hs=>(roots s hs).symm ▸pg) covered i0 _ Q _ rank _ w K kp cap
  · intro F _ a ha
    exact base_physical E F p pg D a ha
  · intro F _
    have lengths (L : List (Index (R n))) : (tableAxes F p L).length≤2*L.length:=by
      induction L with
      | nil=>simp [tableAxes]
      | cons i L ih=>
        change (axisList p (readLine F p i)++tableAxes F p L).length≤_
        rw [List.length_append,List.length_cons]
        have lim:=axis_length p (readLine F p i)
        omega
    exact (Nat.add_le_add_right (lengths D) T.length).trans count
  · intro F _ _ good C hc
    exact single_root_free F good (root_is_crossing pg k l distinct F good) C
      (leaf_queries F T (fun s hs=>Or.inl (roots s hs)) _ (based_query F p (Or.inl rfl) D) C hc)

end
end NoFourCircle.ThirdLayer.MergedRootLines
