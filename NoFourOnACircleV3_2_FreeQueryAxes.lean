import NoFourOnACircleV3_2_PaperMarkedVacancies

/-! # The geometric no-internal-chord test follows from labelled compatibility -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoColourPopulation MomentVacancy PopulationTransfer FirstDirections FirstSource PaperScale
open TwoAxisRoots AxisVacancy RootTestGeometry JointPattern.Grid JointPattern.Codegree SecondGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

/-- For an individually legal pair of labelled mark sets every chord
whose endpoints are already marked has opposite labels. Hence only the
actually forced cross-chord axes need to be omitted. -/
theorem clean_of_free {n r} (I Q : List Site) (ok : PaperCompatible n r (markSet I) (markSet Q))
    (A : Finset Axis) (free : freeAxes n r I Q A.toList) (a) (ha : a∈A)
    (g : Chord) (hg : g∈reflectedPairs (grid n) (heavyB r) a) :
    ¬ends g⊆I.toFinset∪Q.toFinset := by
  intro subset
  have old (x : Site) (h : x∈I.toFinset) : point x∈markSet I:=
    List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) (List.mem_toFinset.mp h))
  have new (x : Site) (h : x∈Q.toFinset) : point x∈markSet Q:=
    List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) (List.mem_toFinset.mp h))
  have hs (x) (h : x∈ends g) := Finset.mem_union.mp (subset h)
  have h1:=hs g.1 (Finset.mem_insert_self _ _)
  have h2:=hs g.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have info:=(mem_pairs _ _ _ _).mp hg
  obtain ⟨d,hd,alignment⟩:=List.any_eq_true.mp info.2.2.2.1
  have par:=of_decide_eq_true alignment
  have rev : parallel d (point g.2) (point g.1):=by unfold parallel at *;linarith only [par]
  have ab : JointPattern.Grid.heavy n (directions r) (point g.1) (point g.2):=
    ⟨List.mem_toFinset.mpr (grid_point info.1),d,List.mem_toFinset.mpr hd,par⟩
  have ba : JointPattern.Grid.heavy n (directions r) (point g.2) (point g.1):=
    ⟨List.mem_toFinset.mpr (grid_point info.2.1),d,List.mem_toFinset.mpr hd,rev⟩
  have diff : point g.1≠point g.2:=fun z=>info.2.2.1 (point_inj z)
  have ax:=info.2.2.2.2
  have normal := Finset.mem_toList.mpr ha
  rcases h1 with p|p <;> rcases h2 with q|q
  · exact ok.2.1.2 _ (old _ p) _ (old _ q) diff ab
  · exact free _ (new _ q) _ (old _ p) ba (((ProbeGraph.axis_symmetric g.2 g.1).trans ax).symm ▸normal)
  · exact free _ (new _ p) _ (old _ q) ab (ax.symm ▸normal)
  · exact ok.2.2.1.2 _ (new _ p) _ (new _ q) diff ab

/-- Simultaneous bound for all unforced queried axes in the original
bandwidth construction, with no numerical input required from callers. -/
theorem unforced_paper_vacancies {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃E : Construction c n,PatternLaw E ∧
    ∀(slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (I Q : List Site) (A : Finset Axis),
    (∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a)) →
    I.Nodup → Q.Nodup → PaperCompatible n (R n) (markSet I) (markSet Q) →
    freeAxes n (R n) I Q A.toList → I.length+Q.length+2*A.card≤R n →
    let w:=chordWeight n E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    let L:=LocalProbeLoss.leading n E.H E.α E.β I Q
    |(n:ℝ)^(I.length+Q.length)*(vacancyMass E I Q A:ℝ)-
      ((L*(∏a∈A,(1-(∑g∈physicalBase n a,w a g))):ℚ):ℝ)| ≤ ∑S∈A.powerset,queryError E I Q S := by
  filter_upwards [paper_marked_vacancies cp] with n law
  obtain ⟨E,pat,all⟩:=law
  exact ⟨E,pat,fun slot off I Q A axes di dq ok free dim=>
    all slot off I Q A axes di dq ok free dim (clean_of_free I Q ok A free)⟩

/-- A query occupied by any prescribed opposite-label pair annihilates
the complete product, even when there are other random query axes. -/
theorem forced_family_zero {c n} (E : Construction c n) (I Q : List Site) (A : Finset Axis)
    (forced : ¬freeAxes n (R n) I Q A.toList) : vacancyMass E I Q A=0 := by
  unfold freeAxes at forced
  push_neg at forced
  obtain ⟨p,hp,u,hu,chord,axis⟩:=forced
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨_,d,hd,par⟩:=chord
  by_cases ne : z=v
  · subst v
    let M:=asExperiment E
    apply Finset.sum_eq_zero
    intro j hj
    have apart:=labels_disjoint M j hj z
    have no : ¬(I.toFinset⊆(M.first j).toFinset ∧ Q.toFinset⊆(M.second j).toFinset) := fun h=>
      apart (List.mem_toFinset.mp (h.1 (List.mem_toFinset.mpr hz))) (List.mem_toFinset.mp (h.2 (List.mem_toFinset.mpr hv)))
    change (M.law.mass j*markMask M I Q j)*_=0
    rw [markMask,if_neg no,mul_zero,zero_mul]
  have hb : heavyB (R n) z v=true := by
    apply List.any_eq_true.mpr
    refine ⟨d,List.mem_toFinset.mp hd,decide_eq_true ?_⟩
    unfold parallel at par ⊢
    linarith only [par]
  let M:=asExperiment E
  have ha : ProbeGraph.axisOf z v∈A:=by rw [ProbeGraph.axis_symmetric z v];exact Finset.mem_toList.mp axis
  apply Finset.sum_eq_zero
  intro j _
  change (M.law.mass j*markMask M I Q j)*(∏a∈A,vacancy (heavyB (R n)) (M.first j) (M.second j) a)=0
  by_cases mark : I.toFinset⊆(M.first j).toFinset ∧ Q.toFinset⊆(M.second j).toFinset
  · have yes := (occupied_iff_chord (heavyB (R n)) (M.first j) (M.second j) (ProbeGraph.axisOf z v)).mpr
      ⟨z,List.mem_toFinset.mp (mark.1 (List.mem_toFinset.mpr hz)),v,List.mem_toFinset.mp (mark.2 (List.mem_toFinset.mpr hv)),ne,hb,rfl⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ha (show vacancy _ _ _ _=0 from if_pos yes))
  · rw [markMask,if_neg mark,mul_zero,zero_mul]

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
