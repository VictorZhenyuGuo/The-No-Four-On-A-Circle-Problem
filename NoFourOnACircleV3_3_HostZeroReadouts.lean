import NoFourOnACircleV3_3_HostPaperRecordEncoding
import NoFourOnACircleV3_3_HostFrozenReferenceSlot
import NoFourOnACircleV3_3_HostZeroMoments
import NoFourOnACircleV3_3_HostThirdMSERecords

/-! # Zeroth moments on the original atom space for all feasible records -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy HostFrozenLine.Local
noncomputable section
attribute [local instance] Classical.propDecidable

def lineZero {c n host} (E : HostPopulation.Construction c n host) (d x : Site) (F : LineRecords.Record Site) :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*(if actualRecord d x (HostTransfer.first E j) (HostTransfer.second E j)=F then 1 else 0:ℚ)

theorem atom_sum {c n host} (E : HostPopulation.Construction c n host) (f : E.population.Ω→ℚ) :
    (∑j∈HostTransfer.atoms E,E.population.mass j*f j)=∑j,E.population.mass j*f j:=by
  rw [HostTransfer.atoms,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro j _
  by_cases h:0<E.population.mass j
  · exact if_pos h
  · have eq:=le_antisymm (le_of_not_gt h) (E.population.nonneg j)
    change (if 0<E.population.mass j then _ else 0)=_
    rw [if_neg h,eq,zero_mul]

theorem zero_read {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site)
    (v : Option (line n host (point (direction (R n) i)) (point p))×Option (line n host (point (direction (R n) i)) (point p))) :
    lineZero E (direction (R n) i) p (siteRecord v)=recordTable E (point (direction (R n) i)) (point p) v.1 v.2:=by
  let b:=direction (R n) i
  change (∑j∈HostTransfer.atoms E,E.population.mass j*(if actualRecord b p (HostTransfer.first E j) (HostTransfer.second E j)=siteRecord v then 1 else 0:ℚ))=_
  rw [atom_sum E];apply Finset.sum_congr rfl;intro j _
  let o:=observed E (point b) (point p) j
  have obs : siteRecord o=actualRecord b p (HostTransfer.first E j) (HostTransfer.second E j):=HostThird.line_decode E i p j
  change E.population.mass j*(if actualRecord b p (HostTransfer.first E j) (HostTransfer.second E j)=siteRecord v then 1 else 0:ℚ)=
    (if o.1=v.1 ∧ o.2=v.2 then E.population.mass j else 0)
  rw [←obs,site_record_injective.eq_iff,Prod.ext_iff];split <;> simp_all

theorem line_zero_at {c n host} (E : HostPopulation.Construction c n host) (cmp : recordComparison E) (i : Index (R n))
    (p : Site) (F : LineRecords.Record Site) (sup : supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun z=>aligned (direction (R n) i) p z=true)) F)
    (valid : distinctRecord F) :
    let d:=direction (R n) i
    ((|lineZero E d p F-(HostTransfer.modelData E).model.recordDensity d p F/(n:ℚ)^recordSize F|:ℚ):ℝ)≤(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F:=by
  intro d
  let L:=line n host (point d) (point p)
  let place (z : Site) (hz : z∈(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned d p y=true)) : L:=by
    have mem:=(HostThird.mem_sites (HostTransfer.modelData E) z).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
    exact ⟨point z,List.mem_toFinset.mpr ((HostKernel.mem_line ..).mpr ⟨mem.1,of_decide_eq_true (Finset.mem_filter.mp hz).2,mem.2⟩)⟩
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
end NoFourCircle.ThirdLayer.HostMergedRootLines
