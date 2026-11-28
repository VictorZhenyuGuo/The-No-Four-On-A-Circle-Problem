import NoFourOnACircleV3_3_HostFrozenPhysicalTable
import NoFourOnACircleV3_3_HostOuterRootWeight
import NoFourOnACircleV3_3_HostNaturalRootTable

/-! # The double-root frozen-line integral including both diagonals in the finite table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option exponentiation.threshold 12000

theorem candidate_response_bound {c n host p q U V} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (x : Site) (pg : x∈grid n) (ph : point x∈host) (i : Index (R n)) (on : key x i∈merged p q U V) (b : Direction)
    (F : Table n host p q U V) :
    |candidateFactor (candidateHook x pg ph i on) (HostTransfer.modelData E).model F*lineResponse (HostTransfer.modelData E).model F x (indexes (R n) (keepForced b))|≤
      (2:ℚ)^512*(9*E.H)^5 :=by
  let m:=(HostTransfer.modelData E).model
  have byLine (D : List (Index (R n))) : |lineResponse m F x D|≤(9*E.H)^D.length :=by
    induction D with
    | nil=>simp [lineResponse,Nibble.product]
    | cons j D ih=>
      change |m.response _ _ _ false none*lineResponse m F x D|≤_
      rw [abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul (HostThird.response_cap (HostTransfer.modelData E) lw ..).2 ih (abs_nonneg _) (by positivity [E.width])
  have first : |candidateFactor (candidateHook x pg ph i on) (HostTransfer.modelData E).model F|≤(2:ℚ)^512:=by
    unfold candidateFactor;split_ifs <;> simp only [mul_zero,mul_one,abs_zero] <;> first | exact HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive ai bi x ((HostThird.mem_sites _ _).mpr ⟨PopulationTransfer.grid_point pg,ph⟩) | positivity
  rw [abs_mul]
  exact mul_le_mul first ((byLine _).trans (pow_le_pow_right₀ (by linarith only [E.width]) (kept_index_count _ _))) (abs_nonneg _) (by positivity)

theorem frozen_pair_integral {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (law : HostPopulation.PatternLaw E) (window : MomentPaperWindow E)
    (dim0 : 68+4*truncationOrder n≤R n) (p q : Site) (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host) (i : Index (R n))
    (onLine : aligned (direction (R n) i) p q=true) (T : List (Selector (R n))) (ord : T.length≤truncationOrder n)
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
    let pred:=∑F∈Finset.univ.filter (fun F : Table n host p q U V=>F k=v),w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))
    let act:=∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) m.heavy
      (frozenBase n b p (siteRecord v) (freeKept m n p b) (freeKept m n q b)) (T.map MergedRootLines.Selector.test))
    MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card*((|act-pred|:ℚ):ℝ)≤
      (realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize (siteRecord v) := by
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
  have gate:=complete_root_pair_transfer E law window dim0 b pg qg left right P
    (clean_frozen_roots k rfl onLine v valid reg) (normal.le.trans count) Y (fun F hF=>extends_frozen k v F (Finset.mem_filter.mp hF).2)
    A (fun F _ a ha=>(List.mem_append.mp ha).elim (based_query F p (Or.inl rfl) _ a) (based_query F q (Or.inr rfl) _ a)) T ord roots covered i
    (fun F _ a ha=>(List.mem_append.mp ha).elim (base_physical E F p pg _ a) (base_physical E F q qg _ a))
    (20+T.length) (fun F _=>Nat.add_le_add_right (countA F) _) (by change 2*Fintype.card (Slots p q U V)+2*(20+T.length)≤_;omega)
    w (fun F _=>by
      dsimp only [w];rw [abs_mul]
      apply (mul_le_mul (candidate_response_bound E lw window.first window.second p pg ph i pi b F)
        (candidate_response_bound E lw window.first window.second q qg qh i qi b F) (abs_nonneg _) (by positivity [E.width])).trans_eq
      unfold outerRootCap;ring)
  change MergedRootLines.selectionCount _ _*((|∑F∈Y,w F*(_-_)|:ℚ):ℝ)≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^prescribed (demands n host p q U V P) at gate
  rw [normal] at gate
  rw [phys]
  change MergedRootLines.selectionCount _ _*((|(∑F∈Y,w F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F))-
    ∑F∈Y,w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤_
  rw [←Finset.sum_sub_distrib]
  simp only [←mul_sub]
  exact gate

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
