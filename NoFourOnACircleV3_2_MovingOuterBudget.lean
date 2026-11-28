import NoFourOnACircleV3_2_MovingAxisProfile
import NoFourOnACircleV3_2_OuterDirtyTables

/-! # Moving-axis profiles charged to genuine complete outer table masses -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine FrozenLine.Local
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer SquareReference SecondGraph FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

structure MovingCell (n : ℕ) where
  cells : Corner→Finset GridPoint
  holes : Finset Corner
  fixed : Corner→GridPoint
  nonempty : holes.Nonempty
  short : ∀k∈holes,(cells k).card≤n

def MovingCell.family {n : ℕ} (C : MovingCell n) (pins : Finset Site) : Family n pins where
  grade:=C.holes.card
  low:=Finset.card_pos.mpr C.nonempty
  high:=(Finset.card_le_univ _).trans (by decide : Fintype.card Corner≤4)
  witnesses:=(unseenProfiles C.cells C.holes C.fixed pins).image (marksOf C.holes)
  proper:=by
    intro w hw;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    exact ⟨(Finset.mem_filter.mp hx).2.2,Finset.card_image_of_injOn (Finset.mem_filter.mp hx).2.1⟩
  bound:=Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (moving_count n C.cells C.holes C.fixed C.nonempty C.short))

def MovingCell.found {n : ℕ} (C : MovingCell n) (pins seen : Finset Site) :=
  ∃x∈unseenProfiles C.cells C.holes C.fixed pins,marksOf C.holes x⊆seen

/-- Covers are allowed to overlap. The outer cylinder, complete reference
table law, all other marks and all selected gates have already been summed.
No endpoint-to-label injection or new table template is assumed. -/
theorem moving_outer_budget {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    {p q U V} (P : @Table (R n) n p q U V) (clean : CleanDemands (demands n p q U V P))
    (rank : 2*Fintype.card (Slots p q U V)≤R n) (Y : Finset (Table n p q U V)) (ext : ∀F∈Y,extendsRecord P F)
    (L : List (MovingCell n)) (witness : ∀F∈Y,let r:=demands n p q U V P;∃C∈L,C.found (desired r) (needed r F))
    (T : List (Selector (R n))) (A : Table n p q U V→List Axis) (v w : Table n p q U V→ℚ) (K : ℚ) (K0 : 0≤K)
    (av : ∀F∈Y,|v F|≤K) (aw : ∀F∈Y,|w F|≤K) :
    let m:=Fintype.card (Slots p q U V);let s:=prescribed (demands n p q U V P)
    ∑F∈Y,(|v F*signedLeaves F (recordVacancy E (demands n p q U V F)) T (A F)|+
      |w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|)≤
      (K*2^T.length)*((m+L.length:ℕ):ℚ)*((actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1)):=by
  intro m s;let D:=demands n p q U V P
  have cunit (F) (hF : F∈Y) : |coefficient D F|=1:=extension_unit P F (ext F hF)
  have non (F) (hF : F∈Y) : coefficient D F≠0:=by
    intro z;have h:=cunit F hF;rw [z,abs_zero] at h;norm_num at h
  have sized:=demand_size D E.window.positiveR clean
  have cut : (desired D).card+4≤(PaperScale.B n)^10001:=by
    have rp:=E.window.positiveR;have h:=E.window.rank
    have bound:=(all_orders D (prescribedEntry D));have same : arity D (prescribedEntry D)=s:=dimension D _
    have b : R n+4≤PaperScale.B n:=by nlinarith [Nat.one_le_pow 2 (R n) rp]
    rw [same] at bound
    have localCap : (desired D).card≤R n:=sized.le.trans (bound.trans rank)
    exact (by omega : (desired D).card+4≤PaperScale.B n).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have geom:=covered_budget E D (demands_heavy n p q U V P) α β sized cut (diagonal_clean D clean)
    (L.map (fun c=>c.family (desired D))) Y non (fun F hF=>by
      obtain ⟨cell,hc,x,hx,seen⟩:=witness F hF
      exact Or.inr ⟨cell.family _,List.mem_map.mpr ⟨cell,hc,rfl⟩,_,Finset.mem_image_of_mem _ hx,seen⟩)
  simp only [List.length_map] at geom
  have k0 : 0≤K*(2:ℚ)^T.length:=mul_nonneg K0 (by positivity)
  apply le_trans _ ((mul_le_mul_of_nonneg_left geom k0).trans_eq (mul_assoc _ _ _).symm)
  rw [Finset.mul_sum];apply Finset.sum_le_sum;intro F hF
  have cap:=signed_outer_caps E α β trial P F T (A F)
  have t0 : 0≤trueEntry E D F:=by rw [cylinder];exact Finset.sum_nonneg (fun i _=>by split <;> first |exact E.population.nonneg i|exact le_rfl)
  have f0 : 0≤formalEntry E.α E.β E.H D F:=(table_formal_entry E α β P F).1.trans (table_formal_entry E α β P F).2
  have one:=mul_le_mul (av F hF) cap.1 (abs_nonneg _) K0
  have two:=mul_le_mul (aw F hF) cap.2 (abs_nonneg _) K0
  have eq : pairWeight E D F=trueEntry E D F+formalEntry E.α E.β E.H D F:=by
    simp only [pairWeight,abs_mul,cunit F hF,one_mul,abs_of_nonneg t0,abs_of_nonneg f0]
  rw [eq,abs_mul (v F) _,abs_mul (w F) _];exact (add_le_add one two).trans_eq (by ring)

end
end NoFourCircle.ThirdLayer.MergedRootLines
