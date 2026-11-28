import NoFourOnACircleV3_2_FixedMarkVacancies

/-! # The same physical vacant axis shared by two marked roots -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoColourPopulation MomentVacancy PopulationTransfer FirstSource FirstDirections PaperScale TwoAxisRoots
open AxisVacancy SecondGraph FirstLineGraph
noncomputable section
attribute [local instance] Classical.propDecidable

def sharedMass {c n} (E : Construction c n) (I Q : List ThirdLayer.Site) (a : Axis) (k : ℕ) : ℚ :=
  let M:=asExperiment E
  ∑j∈M.atoms,(M.law.mass j*markMask M I Q j)*(vacancy (heavyB (R n)) (M.first j) (M.second j) a)^k

/-- Any positive number of roots using the same vacant axis use the
same gate, also after arbitrary labels have been prescribed. -/
theorem shared_id {c n} (E : Construction c n) (I Q : List ThirdLayer.Site) (a : Axis) (k : ℕ) (kp : 0<k) :
    sharedMass E I Q a k=vacancyMass E I Q {a} := by
  unfold sharedMass vacancyMass
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_singleton]
  congr 1
  unfold vacancy
  split
  · exact zero_pow kp.ne'
  · exact one_pow _

/-- If the prescribed opposite labels already occupy this axis, every
atom contributing to the fixed marks gives a zero shared moment. -/
theorem pinned_axis_zero {c n} (E : Construction c n) (I Q : List ThirdLayer.Site) (u v : ThirdLayer.Site)
    (hu : u∈I) (hv : v∈Q) (ne : u≠v) (heavy : heavyB (R n) u v=true) (a : Axis) (axis : ProbeGraph.axisOf u v=a)
    (k : ℕ) (kp : 0<k) : sharedMass E I Q a k=0 := by
  let M:=asExperiment E
  apply Finset.sum_eq_zero
  intro j _
  by_cases fixed : I.toFinset⊆(M.first j).toFinset ∧ Q.toFinset⊆(M.second j).toFinset
  · have oc:= (occupied_iff_chord (heavyB (R n)) (M.first j) (M.second j) a).mpr
      ⟨u,List.mem_toFinset.mp (fixed.1 (List.mem_toFinset.mpr hu)),v,List.mem_toFinset.mp (fixed.2 (List.mem_toFinset.mpr hv)),ne,heavy,axis⟩
    change (M.law.mass j*markMask M I Q j)*vacancy (heavyB (R n)) (M.first j) (M.second j) a^k=0
    rw [vacancy,if_pos oc,zero_pow kp.ne',mul_zero]
  · change (M.law.mass j*markMask M I Q j)*_=0
    rw [markMask,if_neg fixed,mul_zero,zero_mul]

/-- Two-root shared vacancy for arbitrary fixed label patterns in both
layers. In particular the two prescribed marks can have any of the four
possible ordered pairs of labels. -/
theorem marked_shared_vacancy {c n} (E : Construction c n) (law : PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (i : SecondGraph.Dir (R n)) (b : ℤ) (I Q : List ThirdLayer.Site) (di : I.Nodup) (dq : Q.Nodup)
    (ok : PaperCompatible n (R n) (markSet I) (markSet Q)) (k : ℕ) (kp : 0<k)
    (dim : I.length+Q.length+2≤R n) (small : 2*W E.H≤n)
    (cut : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001)
    (free : freeAxes n (R n) I Q [commonAxis i b])
    (clean : ∀g∈physicalBase n (commonAxis i b),¬ends g⊆I.toFinset∪Q.toFinset) :
    let a:=commonAxis i b
    let d:=point (direction (R n) i)
    let w:=chordWeight n E.H E.α E.β (fun _=>d)
    let L:=LocalProbeLoss.leading n E.H E.α E.β I Q
    |(n:ℝ)^(I.length+Q.length)*(sharedMass E I Q a k:ℝ)-
      ((L*(1-∑g∈physicalBase n a,w a g):ℚ):ℝ)| ≤ queryError E I Q ∅+queryError E I Q {a} := by
  let a:=commonAxis i b
  let A : Finset Axis:={a}
  have lst : A.toList=[a]:=by simp [A]
  have base:=fixed_mark_vacancies E law ai bi (fun _=>i) (fun _=>b) I Q A
    (fun z hz=>Finset.mem_singleton.mp hz) di dq ok (lst.symm ▸free) (by simpa [A] using dim) small cut
    (fun z hz=>Finset.mem_singleton.mp hz ▸clean)
  dsimp only at base ⊢
  rw [shared_id E I Q a k kp]
  have ps : A.powerset={∅,{a}} := by ext S;simp [A,Finset.subset_singleton_iff]
  rw [ps] at base
  simpa [A,add_comm] using base

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
