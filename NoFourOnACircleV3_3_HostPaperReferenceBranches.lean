import NoFourOnACircleV3_3_HostSelectorProducts

/-! # Exact manuscript reference for every sublist of the original positive tests -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def partnerPart {c n host} (E : HostPopulation.Construction c n host) (e : Chord) (b : Direction) (x : Bool) :=
  ((if x then E.β else E.α)/(n:ℚ))*retainedReference (HostTransfer.modelData E).model e.1 (.partner b x e.2) b

def rootNorm (m : Model) (e f : Chord) :=(2*m.G e.1)⁻¹*(2*m.G f.1)⁻¹

def positiveProduct {c n host} (E : HostPopulation.Construction c n host) (T : List (Selector (R n))) :=
  (T.map (fun s=>HostThird.referenceSlot (HostTransfer.modelData E) (MergedRootLines.Selector.test s))).prod

theorem branch_reference {c n host e f U V} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (T : List (Selector (R n))) (x y : Bool)
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈V)
    (members : ∀s∈T,(s.root=e.1 ∧s.i∈U) ∨(s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i
    rootNorm (HostTransfer.modelData E).model e f*planMean E h t b T x y=partnerPart E e b x*partnerPart E f b y*positiveProduct E T := by
  intro b
  obtain ⟨nd,_,ordinary⟩:=ordinary_subset reg b T sub
  have g:=selected_product E reg U V b T nd members ordinary
  have a:=normalized_root_mean E e.1 h.i e.2 x T U left
  have z:=normalized_root_mean E f.1 h.i f.2 y T V right
  rw [root_plan_product E h t reg b T x y,common]
  change ((2*(HostTransfer.modelData E).model.G e.1)⁻¹*(2*(HostTransfer.modelData E).model.G f.1)⁻¹)*(_*_) = _
  change (2*(HostTransfer.modelData E).model.G e.1)⁻¹*(∏j : U,scalarRole E e.1 h.i e.2 x b T j.val)=partnerPart E e b x*(∏j : U,selectedMass E e.1 b T j.val) at a
  change (2*(HostTransfer.modelData E).model.G f.1)⁻¹*(∏j : V,scalarRole E f.1 h.i f.2 y b T j.val)=partnerPart E f b y*(∏j : V,selectedMass E f.1 b T j.val) at z
  rw [mul_mul_mul_comm,a,z,mul_mul_mul_comm,g];rfl

/-- This includes both compulsory labels on both reflected roots and
pays the common vacancy once. The unexpanded reference side is written
in the original retainedReference and referenceSlot quantities. -/
theorem four_partner_expectation {c n host e f U V} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (a : Axis) (T : List (Selector (R n)))
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈V)
    (members : ∀s∈T,(s.root=e.1 ∧s.i∈U) ∨(s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i
    let m:=(HostTransfer.modelData E).model
    let weight (F : Table n host e.1 f.1 U V):= (1-m.occupancy a)*rootNorm m e f*∑x : Bool,∑y : Bool,planPay (p:=e.1) (q:=f.1) (U:=U) (V:=V) (e:=e) (f:=f) E h t b T x y F
    (∑F : Table n host e.1 f.1 U V,tableLaw (p:=e.1) (q:=f.1) (U:=U) (V:=V) E F*weight F)=
      (1-m.occupancy a)*(∑x : Bool,partnerPart E e b x)*(∑y : Bool,partnerPart E f b y)*positiveProduct E T := by
  intro b m weight
  let cst:=(1-m.occupancy a)*rootNorm m e f
  have linear : (∑F : Table n host e.1 f.1 U V,tableLaw (p:=e.1) (q:=f.1) (U:=U) (V:=V) E F*weight F)=
      ∑x : Bool,∑y : Bool,(1-m.occupancy a)*(rootNorm m e f*planMean E h t b T x y) :=by
    simp only [weight,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro y _
    rw [←pair_plan_mean E h t ((HostThird.mem_sites _ _).mpr ⟨PopulationTransfer.grid_point h.point₁,h.host₁⟩) ((HostThird.mem_sites _ _).mpr ⟨PopulationTransfer.grid_point t.point₁,t.host₁⟩) b T x y,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro F _;ring
  rw [linear]
  have one (x y : Bool) : rootNorm m e f*planMean E h t b T x y=partnerPart E e b x*partnerPart E f b y*positiveProduct E T := branch_reference E h t reg common T x y sub left right members
  simp_rw [one]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _;ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
