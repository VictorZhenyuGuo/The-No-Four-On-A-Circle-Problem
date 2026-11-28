import NoFourOnACircleV3_2_PaperRecordEncoding
import NoFourOnACircleV3_2_FrozenReferenceSlot
import NoFourOnACircleV3_2_AllAxisVacancy

/-! # Zeroth moments on the original atom space for all feasible records -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy FrozenLine.Local
noncomputable section
attribute [local instance] Classical.propDecidable

def lineZero {c n} (E : Construction c n) (d x : Site) (F : LineRecords.Record Site) :=
  let X:=asExperiment E
  ∑j∈X.atoms,X.law.mass j*(if actualRecord d x (X.first j) (X.second j)=F then 1 else 0:ℚ)

theorem atom_sum {c n} (E : Construction c n) (f : E.population.Ω→ℚ) :
    (∑j∈(asExperiment E).atoms,E.population.mass j*f j)=∑j,E.population.mass j*f j:=by
  rw [Experiment.atoms,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro j _
  by_cases h:0<E.population.mass j
  · exact if_pos h
  · have eq:=le_antisymm (le_of_not_gt h) (E.population.nonneg j)
    change (if 0<E.population.mass j then _ else 0)=_
    rw [if_neg h,eq,zero_mul]

theorem zero_read {c n} (E : Construction c n) (i : Index (R n)) (p : Site)
    (v : Option (line n (point (direction (R n) i)) (point p))×Option (line n (point (direction (R n) i)) (point p))) :
    lineZero E (direction (R n) i) p (siteRecord v)=recordTable E (point (direction (R n) i)) (point p) v.1 v.2:=by
  let b:=direction (R n) i;let X:=asExperiment E
  change (∑j∈X.atoms,E.population.mass j*(if actualRecord b p (X.first j) (X.second j)=siteRecord v then 1 else 0:ℚ))=_
  rw [atom_sum E];apply Finset.sum_congr rfl;intro j _
  let o:=observed E (point b) (point p) j
  have mem : key p i∈merged p p {i} ∅:=by simp [merged,face]
  have obs : siteRecord o=actualRecord b p (X.first j) (X.second j):=by
    have convertRoot (z : Site) (same : z=p) :
        siteRecord (observed E (point b) (point z) j)=actualRecord b p (X.first j) (X.second j) →
        siteRecord o=actualRecord b p (X.first j) (X.second j):=by subst z;exact id
    exact convertRoot (pivot p p {i} (key p i)) (by simp [pivot]) (observed_table_record E p p p {i} ∅ i mem j)
  change E.population.mass j*(if actualRecord b p (X.first j) (X.second j)=siteRecord v then 1 else 0:ℚ)=
    (if o.1=v.1 ∧ o.2=v.2 then E.population.mass j else 0)
  rw [←obs,site_record_injective.eq_iff,Prod.ext_iff];split <;> simp_all

theorem line_zero_at {c n} (E : Construction c n) (cmp : recordComparison E) (i : Index (R n))
    (p : Site) (F : LineRecords.Record Site) (sup : supportedRecord ((grid n).filter (fun z=>aligned (direction (R n) i) p z=true)) F)
    (valid : distinctRecord F) :
    let d:=direction (R n) i
    ((|lineZero E d p F-(model E).recordDensity d p F/(n:ℚ)^recordSize F|:ℚ):ℝ)≤(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F:=by
  intro d
  let L:=line n (point d) (point p)
  let place (z : Site) (hz : z∈(grid n).filter (fun y=>aligned d p y=true)) : L:=
    ⟨point z,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨grid_point (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)⟩
  have choose : ∃v : Option L×Option L,siteRecord v=F ∧ (∀u,v.1=some u→v.2≠some u):=by
    cases F with
    | empty=>exact ⟨(none,none),rfl,by simp⟩
    | first x=>exact ⟨(some (place x (sup.1 x rfl)),none),rfl,by simp⟩
    | second y=>exact ⟨(none,some (place y (sup.2 y rfl))),rfl,by simp⟩
    | both x y=>
      let a:=place x (sup.1 x rfl);let b:=place y (sup.2 y rfl)
      refine ⟨(some a,some b),rfl,?_⟩
      intro u au bu
      exact valid x rfl (congrArg (fun z:L=>some (loc z.val)) ((Option.some.inj bu).trans (Option.some.inj au).symm))
  obtain ⟨v,rfl,fe⟩:=choose
  have hs : size v.1 v.2=recordSize (siteRecord v):=by cases v with | mk a b=>cases a <;> cases b <;> rfl
  have hd : point d∈dirs (R n):=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have h:=cmp (point d) (point p) hd v.1 v.2 fe
  rw [←concrete_record_mass E i p v,zero_read E i p v]
  change ((|recordTable E (point d) (point p) v.1 v.2-density E.α E.β E.H v.1 v.2/(n:ℚ)^size v.1 v.2|:ℚ):ℝ)≤_
  simpa only [hs] using h

end
end NoFourCircle.ThirdLayer.MergedRootLines
