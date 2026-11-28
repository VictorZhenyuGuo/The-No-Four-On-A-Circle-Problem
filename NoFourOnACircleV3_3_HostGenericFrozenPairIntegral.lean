import NoFourOnACircleV3_3_HostFrozenPhysicalTable
import NoFourOnACircleV3_3_HostGenericRootPairTransfer
import NoFourOnACircleV3_3_HostFrozenPairIntegral
import NoFourOnACircleV3_3_HostOuterRootWeight
import NoFourOnACircleV3_3_HostNaturalRootTable

/-! # The double-root frozen-line integral including both diagonals in the finite table -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option exponentiation.threshold 12000

theorem frozen_pair_integral {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (law : HostPopulation.PatternLaw E) (k₀ : ℕ) (window : Window E)
    (dim0 : 68+4*k₀≤R n) (p q : Site) (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host) (i : Index (R n))
    (onLine : aligned (direction (R n) i) p q=true) (T : List (Selector (R n))) (ord : T.length≤k₀)
    (roots : ∀s∈T,s.root=p ∨s.root=q) :
    let b:=direction (R n) i;let keep:=keepForced b;let D:=indexes (R n) keep
    let U:=(sides p keep keep T).1;let V:=(sides p keep keep T).2
    ∃pi : key p i∈merged p q U V,∃qi : key q i∈merged p q U V,
    ∀v : Option (carrier n host p q U (key p i))×Option (carrier n host p q U (key p i)),
    (∀x,v.1=some x→v.2≠some x) → ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q →
    supportedRecord ((grid n).filter (fun z=>aligned b p z=true)) (siteRecord v) →
    let m:=(HostTransfer.modelData E).model;let k : Slots p q U V:=⟨key p i,pi⟩
    let w (F : Table n host p q U V):=candidateFactor (candidateHook p pg ph i pi) m F*lineResponse m F p D*
      (candidateFactor (candidateHook q qg qh i qi) m F*lineResponse m F q D)
    let A (F : Table n host p q U V):=tableAxes F p D++tableAxes F q D
    let pred:=∑F∈Finset.univ.filter (fun F : Table n host p q U V=>F k=v),w F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F))
    let act:=∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) m.heavy
      (frozenBase n b p (siteRecord v) (freeKept m n p b) (freeKept m n q b)) (T.map MergedRootLines.Selector.test))
    MergedRootLines.selectionCount (k₀) (SecondGeometry.directions (R n)).card*((|act-pred|:ℚ):ℝ)≤
      sourceError n E.H k₀/(n:ℝ)^recordSize (siteRecord v) := by
  intro b keep D U V
  obtain ⟨left,right,sel⟩:=side_keys p q keep keep T roots
  have l j (mem : j∈U) : key p j∈merged p q U V:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)
  have r j (mem : j∈V) : key q j∈merged p q U V:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)
  have own : i∈D:=index_mem i keep (by simp [b,keep,keepForced])
  let pi:=l _ (left _ own);let qi:=r _ (right _ own);refine ⟨pi,qi,?_⟩
  intro v valid reg sup m k w A pred act
  let Y:=(Finset.univ : Finset (Table n host p q U V)).filter (fun F=>F k=v)
  have covered s (hs : s∈T) : key s.root s.i∈merged p q U V:=by
    rcases sel s hs with ⟨eq,a⟩|⟨eq,a⟩
    · rw [eq];exact l _ a
    · rw [eq];exact r _ a
  have phys:=frozen_pair_physical E pg qg ph qh i (fun j hj=>l j (left j hj)) (fun j hj=>r j (right j hj)) pi qi v sup T covered
  change act=∑F∈Y,w F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F) at phys
  let P:=frozenTemplate k v
  have normal : prescribed (demands n host p q U V P)=recordSize (siteRecord v):=prescribed_frozen .. 
  have count : recordSize (siteRecord v)≤2:=by cases siteRecord v <;> simp [recordSize]
  have capR := domain_size p q keep keep T
  change Fintype.card (Slots p q U V)≤D.length+D.length+T.length at capR
  have Ds : D.length≤5:=kept_index_count _ _
  have countA (F : Table n host p q U V) : (A F).length≤20:=paper_axis_rank (p,p) (q,q) b b F
  have gate:=complete_root_pair_transfer E law k₀ window dim0 b pg qg left right P
    (clean_frozen_roots k rfl onLine v valid reg) (normal.le.trans count) Y (fun F hF=>extends_frozen k v F (Finset.mem_filter.mp hF).2)
    A (fun F _ a ha=>(List.mem_append.mp ha).elim (based_query F p (Or.inl rfl) _ a) (based_query F q (Or.inr rfl) _ a)) T ord roots covered i
    (fun F _ a ha=>(List.mem_append.mp ha).elim (base_physical E F p pg _ a) (base_physical E F q qg _ a))
    (20+T.length) (fun F _=>Nat.add_le_add_right (countA F) _) (by change 2*Fintype.card (Slots p q U V)+2*(20+T.length)≤_;omega)
    w (fun F _=>by
      dsimp only [w];rw [abs_mul]
      apply (mul_le_mul (candidate_response_bound E lw window.first window.second p pg ph i pi b F)
        (candidate_response_bound E lw window.first window.second q qg qh i qi b F) (abs_nonneg _) (by positivity [E.width])).trans_eq
      unfold outerRootCap;ring)
  change MergedRootLines.selectionCount _ _*((|∑F∈Y,w F*(_-_)|:ℚ):ℝ)≤sourceError n E.H k₀/(n:ℝ)^prescribed (demands n host p q U V P) at gate
  rw [normal] at gate
  rw [phys]
  change MergedRootLines.selectionCount _ _*((|(∑F∈Y,w F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F))-
    ∑F∈Y,w F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F))|:ℚ):ℝ)≤_
  rw [←Finset.sum_sub_distrib]
  simp only [←mul_sub]
  exact gate

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
