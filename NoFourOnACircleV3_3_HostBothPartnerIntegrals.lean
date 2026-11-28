import NoFourOnACircleV3_3_HostRootPairTransfer
import NoFourOnACircleV3_3_HostOuterRootWeight
import NoFourOnACircleV3_3_HostNaturalRootTable
import NoFourOnACircleV3_3_HostRegularPartnerExcess

/-! # Weighted fixed-order comparison over every positive table of a reflected pair -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss SecondGraph BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

def tagChoice {r n host p q U V} (h : @Hook r n host p q U V) (F : Table n host p q U V) : Bool :=
  if tagged h F false then false else true

theorem tagChoice_ok {r n host p q U V} (h : @Hook r n host p q U V) (F : Table n host p q U V)
    (old : isOld h F) : tagged h F (tagChoice h F) :=by
  unfold tagChoice;split_ifs with ok
  · exact ok
  · exact old.resolve_left ok

theorem sum_by_colour {X : Type*} [Fintype X] (w : X→ℚ) (tag : X→Bool×Bool)
    (B : Bool×Bool→Finset X) (inside : ∀a x,x∈B a↔w x≠0 ∧ tag x=a) :
    (∑x,w x)=∑a : Bool×Bool,∑x∈B a,w x := by
  classical
  have split (a) : (∑x∈B a,w x)=∑x,if tag x=a then w x else 0:=by
    rw [←Finset.sum_filter];apply Finset.sum_subset_zero_on_sdiff
    · intro x h;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((inside a x).mp h).2⟩
    · intro x hx;by_contra ne;exact (Finset.mem_sdiff.mp hx).2 ((inside a x).mpr ⟨ne,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2⟩)
    · simp
  simp_rw [split];rw [Finset.sum_comm];simp

theorem both_partner_integrals {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (window : MomentPaperWindow E) (dim0 : 68+4*truncationOrder n≤R n)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (ehh : point e.1∈host ∧ point e.2∈host) (fhh : point f.1∈host ∧ point f.2∈host)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (T : List (Selector (R n)))
    (roots : ∀s∈T,s.root=e.1 ∨ s.root=f.1) (ord : T.length≤truncationOrder n) :
    let b:=direction (R n) i;let keep:=keepForced b;let U:=(sides e.1 keep keep T).1;let V:=(sides e.1 keep keep T).2
    let m:=(HostTransfer.modelData E).model;let S:=MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card
    ∃ h : Forced n host e.1 f.1 U V e,∃t : Forced n host e.1 f.1 U V f, h.i=i ∧ t.i=i ∧
    S*((|(∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o)
      (fixedOrder (grid n) m.heavy (times (keptRoot m n e keep) (keptRoot m n f keep)) (T.map MergedRootLines.Selector.test)))-
      ∑F : Table n host e.1 f.1 U V,twoRootCoefficient h t m keep keep F*(tableLaw E F*
        signedLeaves F (modelVacancies E) T (twoRootAxes e f keep keep F))|:ℚ):ℝ)≤
      4*(realWidth c n)^(-21:ℝ)/(n:ℝ)^2 :=by
  intro b keep U V m S
  obtain ⟨h,t,sz,ct,phys⟩:=real_axis_pair E m rfl i z e f eh fh ehh fhh T roots
  have he:=reflecting_alignment i z e eh
  have te:=reflecting_alignment i z f fh
  refine ⟨h,t,along_unique he.1 h.alignedPair he.2,along_unique te.1 t.alignedPair te.2,?_⟩
  change Fintype.card (Slots e.1 f.1 U V)≤10+T.length at sz
  have sides_ok:=side_keys e.1 f.1 keep keep T roots
  obtain ⟨left,right,sel⟩:=sides_ok
  have keyIn s (hs : s∈T) : key s.root s.i∈merged e.1 f.1 U V:=by
    rcases sel s hs with ⟨eq,a⟩|⟨eq,a⟩
    · rw [eq];exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ a)
    · rw [eq];exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
  let D:=demands n host e.1 f.1 U V
  let w:=twoRootCoefficient h t m keep keep
  let A:=fun F : Table n host e.1 f.1 U V=>twoRootAxes e f keep keep F
  let delta:=fun F : Table n host e.1 f.1 U V=>w F*(signedLeaves F (recordVacancy E (D F)) T (A F)-
    tableLaw E F*signedLeaves F (modelVacancies E) T (A F))
  let colour:=fun F : Table n host e.1 f.1 U V=>(tagChoice h.partner F,tagChoice t.partner F)
  let B:=fun a : Bool×Bool=>Finset.univ.filter (fun F=> delta F≠0 ∧ colour F=a)
  have inside a F : F∈B a ↔ delta F≠0 ∧ colour F=a:=Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have localBound (a : Bool×Bool) : S*((|∑F∈B a,delta F|:ℚ):ℝ)≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
    let P:=partnersTemplate h.partner t.partner a.1 a.2
    have size:=prescribed_partners h.partner t.partner (distinct_partner_slots h t reg) a.1 a.2
    have extend (F) (mem : F∈B a) : extendsRecord P F:=by
      obtain ⟨nz,tag⟩:=(inside a F).mp mem
      have wn : w F≠0:=fun eq=>nz (by simp only [delta,eq,zero_mul])
      have old₁ : isOld h.partner F:=by by_contra no;simp [w,twoRootCoefficient,Forced.prefactor,no] at wn
      have old₂ : isOld t.partner F:=by by_contra no;simp [w,twoRootCoefficient,Forced.prefactor,no] at wn
      exact extends_partners _ _ _ _ F (congrArg Prod.fst tag ▸tagChoice_ok _ F old₁) (congrArg Prod.snd tag ▸tagChoice_ok _ F old₂)
    have x:=complete_root_pair_transfer E law window dim0 b h.point₁ t.point₁ left right P
      (clean_partner_template i z e f eh fh reg U V h t a.1 a.2) size.le (B a) extend A
      (fun F _ a ha=>(List.mem_append.mp ha).elim (based_query F e.1 (Or.inl rfl) _ a) (based_query F f.1 (Or.inr rfl) _ a))
      T ord roots keyIn i
      (fun F _ a ha=>(List.mem_append.mp ha).elim (base_physical E F e.1 h.point₁ _ a) (base_physical E F f.1 t.point₁ _ a))
      (20+T.length) (fun F _=>Nat.add_le_add_right (ct F) _) (by change 2*Fintype.card (Slots e.1 f.1 U V)+2*(20+T.length)≤_;omega) w (fun F _=>full_coefficient_bound E lw window.first window.second h t b F)
    change S*((|∑F∈B a,delta F|:ℚ):ℝ)≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^prescribed (demands n host e.1 f.1 U V P) at x
    rw [show prescribed (demands n host e.1 f.1 U V P)=2 from size] at x
    exact x
  rw [phys]
  change S*((|(∑F,w F*signedLeaves F (recordVacancy E (D F)) T (A F))-
    ∑F,w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤_
  rw [←Finset.sum_sub_distrib]
  simp only [←mul_sub]
  change S*((|∑F,delta F|:ℚ):ℝ)≤_
  rw [sum_by_colour delta colour B inside]
  have S0 : 0≤S:=by dsimp [S,MergedRootLines.selectionCount];positivity
  apply (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs ..)) S0).trans
  rw [Rat.cast_sum,Finset.mul_sum]
  apply (Finset.sum_le_sum (fun a _=>localBound a)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Nat.reduceMul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
