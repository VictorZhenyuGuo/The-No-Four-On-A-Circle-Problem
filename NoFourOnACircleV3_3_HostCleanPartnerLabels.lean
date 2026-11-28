import NoFourOnACircleV3_3_HostTrialRootProducts
import NoFourOnACircleV3_3_HostMergedIntersections
import NoFourOnACircleV3_3_HostPartnerTemplates
import NoFourOnACircleV3_3_HostOuterRootWeight

/-! # Compulsory colours are unique and candidate roots absent on every clean table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem clean_hook_exclusive {r n host p q U V} (F : @Table r n host p q U V) (clean : CleanDemands (demands n host p q U V F))
    (h : Hook n host p q U V) : ∀x y,tagged h F x→tagged h F y→x=y:=by
  let k:=h.slot;let z:=h.position
  have diff (one : tagged h F false) (two : tagged h F true) : False :=by
    change (F k).1=some z at one;change (F k).2=some z at two
    apply clean.positiveMarks;left;refine ⟨k,z.val,?_,?_⟩
    · change z.val∈points (F k).1;rw [one];simp [points]
    · change z.val∈points (F k).2;rw [two];simp [points]
  intro x y a b
  cases x <;> cases y <;> first | rfl | exact (diff a b).elim | exact (diff b a).elim

theorem clean_remove_candidates {r n : ℕ} {host : Finset GridPoint} {e f : Chord} {U V : Finset (Index r)} (rp : 1≤r) (b : Direction)
    (h : @Forced r n host e.1 f.1 U V e) (t : @Forced r n host e.1 f.1 U V f) (F : @Table r n host e.1 f.1 U V)
    (clean : CleanDemands (demands n host e.1 f.1 U V F)) (left : ∀i∈indexes r (keepForced b),i∈U)
    (right : ∀i∈indexes r (keepForced b),i∈V) :
    ¬isOld h.candidate F ∧ ¬isOld t.candidate F :=by
  obtain ⟨i,hi,j,hj,ne⟩:=retained_two rp b
  constructor
  · intro old;have pin:=hook_in_positive h.candidate F old
    exact clean_candidate F clean e.1 h.point₁ i j ne (firstSlot e.1 f.1 U V ⟨i,left _ hi⟩).prop
      (firstSlot e.1 f.1 U V ⟨j,left _ hj⟩).prop pin
  · intro old;have pin:=hook_in_positive t.candidate F old
    exact clean_candidate F clean f.1 t.point₁ i j ne (secondSlot e.1 f.1 U V ⟨i,right _ hi⟩).prop
      (secondSlot e.1 f.1 U V ⟨j,right _ hj⟩).prop pin

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
