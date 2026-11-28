import NoFourOnACircleV3_3_HostCleanFrozenTemplate
import NoFourOnACircleV3_3_HostOuterDirtyTables
import NoFourOnACircleV3_2_FrozenRegular

/-! # Frozen-record geometric losses on the manuscript's line-moment scale -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

theorem prescribed_frozen {r n host p q U V} (k : @Slots r p q U V) (v) :
    prescribed (demands n host p q U V (frozenTemplate k v))=recordSize (siteRecord v) := by
  change ∑j,size (frozenTemplate k v j).1 (frozenTemplate k v j).2=_
  rw [Finset.sum_eq_single k]
  · rw [frozenTemplate,Function.update_self]
    rcases v with ⟨x,y⟩;cases x <;> cases y <;> rfl
  · intro j _ ne;simp [frozenTemplate,ne,size]
  · simp

theorem extends_frozen {r n host p q U V} (k : @Slots r p q U V) (v) (F : Table n host p q U V) (hit : F k=v) :
    extendsRecord (frozenTemplate k v) F := by
  intro j
  by_cases h:j=k
  · subst j;rw [frozenTemplate,Function.update_self,hit];simp [retainsOption]
  · simp [frozenTemplate,h,retainsOption]

private theorem in_frozen_marks {n host d l} (v : Option (line n host d l)×Option (line n host d l))
    (u : GridPoint) (atU : u∈points v.1++points v.2) : loc u∈frozenMarks (siteRecord v) := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> simp_all [points,frozenMarks,siteRecord,unpackRecord]
  rcases atU with rfl|rfl <;> simp

theorem clean_frozen_roots {r n host p q U V} (k : @Slots r p q U V) (pk : key p k.val.1=k.val)
    (pq : aligned (direction r k.val.1) p q=true) (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val))
    (valid : ∀x,v.1=some x→v.2≠some x) (reg : ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q) :
    CleanDemands (demands n host p q U V (frozenTemplate k v)) := by
  apply clean_frozen_template k pk pq v
  · intro u hu hv
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hu
    obtain ⟨y,hy,eq⟩:=List.mem_map.mp hv
    have same : y=x:=Subtype.ext eq
    exact valid x (by simpa using hx) (by simpa [same] using hy)
  · intro u hu
    have h:=in_frozen_marks v u hu
    exact ⟨fun eq=>reg (Or.inr (Or.inl (eq.symm ▸h))),fun eq=>reg (Or.inr (Or.inr (Or.inl (eq.symm ▸h))))⟩

/-- The paid power of n here is the number of occurrences in the original
complete record, including the empty-record and both two-label cases. -/
theorem frozen_record_excess {c n host p q U V} (E : HostPopulation.Construction c n host) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (k : @Slots (R n) p q U V) (pk : key p k.val.1=k.val) (pq : aligned (direction (R n) k.val.1) p q=true)
    (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val))
    (valid : ∀x,v.1=some x→v.2≠some x) (reg : ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q)
    (rank : 2*Fintype.card (Slots p q U V)≤R n) (Y : Finset (Table n host p q U V)) (fixed : ∀F∈Y,F k=v)
    (bad : ∀F∈Y,¬CleanDemands (demands n host p q U V F)) (T : List (Selector (R n)))
    (A : Table n host p q U V→List Axis) (g h : Table n host p q U V→ℚ)
    (K : ℚ) (K0 : 0≤K) (av : ∀F∈Y,|g F|≤K) (aw : ∀F∈Y,|h F|≤K) :
    let m:=Fintype.card (Slots p q U V);let s:=recordSize (siteRecord v)
    let d:=(SecondGeometry.directions (R n)).card
    ∑F∈Y,(|g F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F)|+
      |h F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|)≤
      (K*2^T.length)*(((m+familyCount m s d:ℕ):ℚ)*((actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1))) := by
  have result:=dirty_outer_budget E ai bi trial (frozenTemplate k v) (clean_frozen_roots k pk pq v valid reg)
    rank Y (fun F memF=>extends_frozen k v F (fixed F memF)) bad T A g h K K0 av aw
  dsimp only at result;simpa only [prescribed_frozen] using result

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
