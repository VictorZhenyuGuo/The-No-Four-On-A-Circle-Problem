import NoFourOnACircleV3_3_HostPairCutoffBudget
import NoFourOnACircleV3_3_HostPairReference
import NoFourOnACircleV3_3_HostThirdReferenceTailBounds
import NoFourOnACircleV3_3_HostReferenceError

/-! # Individual physical and independent tails for two reflected roots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry
noncomputable section

theorem full_product {c n host} (E : HostPopulation.Construction c n host) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (b : Direction) (a : Axis) (e f : Chord)
    (ep : e.1∈(HostTransfer.modelData E).sites) (fp : f.1∈(HostTransfer.modelData E).sites) :
    fullBase E b a e f=pairBase E b a e f*Bonferroni.survive (remainingMasses E b e f):=by
  have weighted (z : Chord) (hp : z.1∈(HostTransfer.modelData E).sites) : referenceWeight (HostTransfer.modelData E).model b z=retainedPartner E b z*
      Bonferroni.survive ((remainingSlots z.1 (keepForced b) (HostTransfer.modelData E).model.dirs).map (referenceSlot E)) :=by
    unfold referenceWeight
    rw [HostThird.reference_product (HostTransfer.modelData E) load z.1 hp b (.partner b false z.2) rfl,HostThird.reference_product (HostTransfer.modelData E) load z.1 hp b (.partner b true z.2) rfl]
    unfold retainedPartner retainedReference
    change E.α*(_*_)+E.β*(_*_)=(E.α*_+E.β*_)*_
    ring
  unfold fullBase pairBase
  rw [weighted e ep,weighted f fp]
  simp only [remainingMasses,Bonferroni.survive,List.map_append,List.prod_append]
  ring

private theorem factorial_eq (k : ℕ) : Bonferroni.factorial k=k.factorial:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Bonferroni.factorial,ih,Nat.factorial_succ,Nat.mul_comm]

theorem pair_tails {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (b : Direction) (a : Axis) (e f : Chord) (ep : e.1∈(HostTransfer.modelData E).sites) (fp : f.1∈(HostTransfer.modelData E).sites) :
    let k:=truncationOrder n
    let xs:=remainingMasses E b e f
    let B:=pairBase E b a e f
    let t:=(2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^2
    |fullBase E b a e f-B*Bonferroni.alternate xs k|≤t ∧
    |B*Bonferroni.elementary xs k|≤t ∧ 2*(t:ℝ)≤(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
  intro k xs B t
  have gates v : |1-(HostTransfer.modelData E).model.occupancy v|≤1:=by change |1-(HostTransfer.modelData E).occupancy v|≤1;have h:=w.trial v;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have cap:=HostThird.retained_partner_cap (HostTransfer.modelData E) load b
  let C:=2*referenceCap E.H
  have C0 : 0≤C:=by dsimp [C,referenceCap];positivity [E.width]
  have weight : |B|≤C^2/(n:ℚ)^2:=by
    unfold B pairBase;rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (n:ℚ)),sq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq]
    exact mul_le_mul ((mul_le_mul (gates a) (cap e ep) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (cap f fp) (abs_nonneg _) C0
  have valid (x : ℚ) (hx : x∈xs) : 0≤x ∧ x≤1:=by
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    exact (List.mem_append.mp hu).elim (HostThird.valid_slot (HostTransfer.modelData E) load _ ep b u) (HostThird.valid_slot (HostTransfer.modelData E) load _ fp b u)
  have elem:=HostThird.square_ordinary_factorial (HostTransfer.modelData E) load e.1 f.1 ep fp b b k
  dsimp only at elem
  rw [factorial_eq,mul_comm (k.factorial:ℚ)] at elem
  have upper : Bonferroni.elementary xs k≤(256:ℚ)^k/k.factorial:=(le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr elem
  have pos (ys : List ℚ) (p : ∀y∈ys,0≤y) (j : ℕ) : 0≤Bonferroni.elementary ys j:=by
    induction ys generalizing j with
    | nil=>cases j <;> simp [Bonferroni.elementary]
    | cons y ys ih=>
      cases j with
      | zero=>exact zero_le_one
      | succ j=>exact add_nonneg (ih (fun u h=>p u (List.mem_cons_of_mem _ h)) _) (mul_nonneg (p y List.mem_cons_self) (ih (fun u h=>p u (List.mem_cons_of_mem _ h)) _))
  have budget (q : ℚ) (hq : |q|≤(256:ℚ)^k/k.factorial) : |B*q|≤t:=by
    rw [abs_mul];apply (mul_le_mul weight hq (abs_nonneg _) (div_nonneg (sq_nonneg C) (sq_nonneg _))).trans_eq
    dsimp [t,C];ring
  refine ⟨?_,budget _ (by rw [abs_of_nonneg (pos xs (fun x hx=>(valid x hx).1) k)];exact upper),?_⟩
  · rw [full_product E load b a e f ep fp,←mul_sub]
    exact budget _ ((Bonferroni.independent_remainder xs valid k).trans upper)
  · have HH : (100:ℚ)≤E.H:=by exact_mod_cast w.width
    have price : (2*referenceCap E.H)^2≤E.H*(referenceCap E.H)^2:=by
      calc
        _ = 4*(referenceCap E.H)^2:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith only [HH]) (sq_nonneg _)
    have ref:=(mul_le_mul_of_nonneg_left (Rat.cast_le (K:=ℝ) |>.mpr (mul_le_mul_of_nonneg_right price (by positivity : (0:ℚ)≤256^k/k.factorial))) (by norm_num : (0:ℝ)≤2)).trans (frozen_ref_error E w.width k)
    have source : 0≤singleSourceBound c n k:=by unfold singleSourceBound;positivity
    have maxRef : refTailBound c n k≤(realWidth c n)^(-21:ℝ):=(le_add_of_nonneg_left source).trans w.reserve
    have paid:=div_le_div_of_nonneg_right (ref.trans maxRef) (sq_nonneg (n:ℝ))
    dsimp only [t]
    push_cast at paid ⊢
    simpa only [mul_div_assoc] using paid

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
