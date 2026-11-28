import NoFourOnACircleV3_2_MergedIntersections
import NoFourOnACircleV3_2_OuterRootWeight

/-! # Full physical two-root comparison loss from a positive mark at a crossing -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy SquareReference PopulationTransfer
open FrozenLine PaperScale TwoColourPopulation MomentVacancy FixedOrder
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 12000
attribute [local instance] Classical.propDecidable

def crossingTables {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) :=
  (Finset.univ:Finset (Table n p q U V)).filter (fun F=>
    ¬Disjoint (desired (demands n p q U V F)) ((sharedSites n p q U V).image loc))

/-- Both old partners and one genuinely additional old mark are present.
The complete table weights are charged and the number of possible
crossings is bounded independently of n. -/
theorem physical_positive_crossings {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eOn : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fOn : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (regular : ¬Exceptional (inventory (R n)).toFinset e f) (U V : Finset (Index (R n))) (he : Forced n e.1 f.1 U V e)
    (hf : Forced n e.1 f.1 U V f) (d : Direction) (T : List (Selector (R n))) (covered : ∀s∈T,key s.root s.i∈merged e.1 f.1 U V) :
    let B:=crossingTables n e.1 f.1 U V
    let keep:=keepForced d
    |∑F∈B,twoRootCoefficient he hf (model E) keep keep F*signedLeaves F
        (recordVacancy E (demands n e.1 f.1 U V F)) T (twoRootAxes e f keep keep F)|≤
      outerRootCap E.H*(Fintype.card (Slots e.1 f.1 U V):ℚ)^2*(4*(2*SecondGraph.W E.H/(n:ℚ))^3) := by
  intro B keep
  let S:=(sharedSites n e.1 f.1 U V).image loc
  let W:=S.image (fun x=>({x}:Finset Site))
  have dis:=anchors_avoid_shared i z e f eOn fOn regular U V
  have ne : e.2≠f.2:=fun same=>regular ⟨true,true,Or.inl same⟩
  have dim (w) (hw : w∈W) : (({e.2,f.2}:Finset Site)∪w).card=3:=by
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hw
    have sub : Disjoint ({e.2,f.2}:Finset Site) {s}:=dis.mono_right (Finset.singleton_subset_iff.mpr hs)
    rw [Finset.card_union_of_disjoint sub,Finset.card_pair ne,Finset.card_singleton]
  have wit (F) (hF : F∈B) : ∃w∈W,w⊆desired (demands n e.1 f.1 U V F):=by
    have ds:= (Finset.mem_filter.mp hF).2
    obtain ⟨s,hp,hs⟩:=Finset.not_disjoint_iff.mp ds
    exact ⟨{s},Finset.mem_image_of_mem _ hs,Finset.singleton_subset_iff.mpr hp⟩
  have ord (w) (hw : w∈W) : (({e.2,f.2}:Finset Site)∪w).card≤(PaperScale.B n)^10001:=by
    rw [dim w hw]
    have b:=E.window.base
    exact (by decide : 3≤2^2).trans ((Nat.pow_le_pow_left b 2).trans (pow_le_pow_right₀ (by omega : 1≤PaperScale.B n) (by decide : 2≤10001)))
  have res:=reflected_table_witness E α β he hf d T covered B W wit ord
  dsimp only at res
  apply res.trans
  have ct : W.card≤(Fintype.card (Slots e.1 f.1 U V))^2:=
    Finset.card_image_le.trans (Finset.card_image_le.trans (shared_count n e.1 f.1 U V))
  let b:=4*(2*SecondGraph.W E.H/(n:ℚ))^3
  have pay : (∑w∈W,4*(2*SecondGraph.W E.H/(n:ℚ))^(({e.2,f.2}:Finset Site)∪w).card)=(W.card:ℚ)*b:=by
    calc
      _ = ∑_∈W,b := Finset.sum_congr rfl (fun w hw=>by rw [dim w hw])
      _ = _ :=by simp
  rw [pay]
  have bp : 0≤b:=by dsimp [b,SecondGraph.W];positivity [E.width]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ct) bp) (by unfold outerRootCap;positivity)

end
end NoFourCircle.ThirdLayer.MergedRootLines
