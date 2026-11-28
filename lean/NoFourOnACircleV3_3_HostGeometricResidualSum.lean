import NoFourOnACircleV3_3_HostCleanDemands
import NoFourOnACircleV3_3_HostReferenceProjection
import NoFourOnACircleV3_3_HostLineDiagonal
import NoFourOnACircleV3_3_HostForcedAxisResidual

/-! # The joint normalized cost of all witnessed exceptional line assignments -/
namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

def actualRate (H : ℚ) (m s : ℕ) := (4:ℚ)^m*4*(2*SecondGraph.W H)^(s+4)
def referenceRate (H : ℚ) (m : ℕ) := (25:ℚ)^m*(4*H)^m
def pairWeight {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  |coefficient r u*trueEntry E r u|+|coefficient r u*formalEntry E.α E.β E.H r u|

private theorem cancel_count (n s h : ℕ) (np : 0<n) (hp : 1≤h) (A : ℚ) :
    (n:ℚ)^(h-1)*(A/(n:ℚ)^(s+h))=A/(n:ℚ)^(s+1) := by
  have x : s+h=(s+1)+(h-1):=by omega
  rw [x,pow_add];field_simp [show (n:ℚ)≠0 by exact_mod_cast np.ne']

/-- Each witness may contain one, two, three or four genuinely new sites.
One summation coordinate is lost for any of these cases. The normalization
on the positive external marks is kept on both sides of the comparison. -/
theorem family_budget {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (sized : (desired r).card=prescribed r) (cap : (desired r).card+4≤(B n)^10001)
    (F : Family n (desired r)) (Y : Finset (∀i,Entry (r i)))
    (nonzero : ∀u∈Y,coefficient r u≠0) (found : ∀u∈Y,∃w∈F.witnesses,w⊆needed r u) :
    ∑u∈Y,pairWeight E r u ≤
      (actualRate E.H (Fintype.card ι) (prescribed r)+referenceRate E.H (Fintype.card ι))/(n:ℚ)^(prescribed r+1) := by
  let s:=prescribed r
  let m:=Fintype.card ι
  let h:=F.grade
  let Z:=2*SecondGraph.W E.H
  have zp : 1≤Z:=by
    have h1 : (1:ℚ)≤1+E.H:=by linarith only [E.width]
    have a:=one_le_pow₀ h1 (n:=4)
    dsimp [Z,SecondGraph.W];linarith only [a]
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have ch : (F.witnesses.card:ℚ)≤(n:ℚ)^(h-1):=by exact_mod_cast F.bound
  have count w (hw : w∈F.witnesses) : ((desired r)∪w).card=(desired r).card+h:=by
    rw [Finset.card_union_of_disjoint (F.proper w hw).1,(F.proper w hw).2]
  have phys:=full_witness_sum E r hd Y F.witnesses nonzero found count α.1 α.2 ((Nat.add_le_add_left F.high _).trans cap)
  have compare : ∑u∈Y,|coefficient r u*trueEntry E r u|≤actualRate E.H m s/(n:ℚ)^(s+1) := by
    rw [sized] at phys
    apply phys.trans
    change (4:ℚ)^m*F.witnesses.card*(4*(Z/(n:ℚ))^(s+h))≤_
    rw [div_pow]
    have num:=pow_le_pow_right₀ zp (Nat.add_le_add_left F.high s)
    have den : 0≤(n:ℚ)^(s+h):=by positivity
    calc
      _ = (4:ℚ)^m*4*(F.witnesses.card*(Z^(s+h)/(n:ℚ)^(s+h))) := by ring
      _ ≤ 4^m*4*((n:ℚ)^(h-1)*(Z^(s+4)/(n:ℚ)^(s+h))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul ch (div_le_div_of_nonneg_right num den) (div_nonneg (pow_nonneg (zero_le_one.trans zp) _) den) (by positivity)
      _ = _ :=by rw [cancel_count n s h E.positive F.low];unfold actualRate;ring
  let rate:=referenceRate E.H m/(n:ℚ)^(s+h)
  let part w := @Finset.filter _ (fun u=>w⊆needed r u) (fun u=>Classical.propDecidable _) Y
  have ref w (hw : w∈F.witnesses) :
      ∑u∈part w,|coefficient r u*formalEntry E.α E.β E.H r u|≤rate :=by
    have v:=projected_reference r E.α E.β E.H α.1 α.2 β.1 β.2 E.width E.positive (fun i=>dirs_nonzero _ (hd i)) w
      (F.proper w hw).1 (part w) (fun u hu=>(@Finset.mem_filter _ (fun u=>w⊆needed r u) (fun u=>Classical.propDecidable _) Y u).mp hu |>.2)
    rw [(F.proper w hw).2] at v
    apply v.trans
    change ((h+1:ℕ):ℚ)^(2*m)*((4*E.H)^m/(n:ℚ)^(s+h))≤rate
    have five : ((h+1:ℕ):ℚ)≤5 :=by exact_mod_cast (by have hi:=F.high;omega : h+1≤5)
    have cmp:=pow_le_pow_left₀ (Nat.cast_nonneg _) five (2*m)
    have simpPow : (5:ℚ)^(2*m)=25^m:=by rw [pow_mul];norm_num
    rw [simpPow] at cmp
    dsimp only [rate,referenceRate]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right cmp (by positivity [E.width])
  have form:=record_union_cost Y F.witnesses (fun w u=>w⊆needed r u)
    (fun u=>|coefficient r u*formalEntry E.α E.β E.H r u|) (fun u=>abs_nonneg _) found rate ref
  have rp : 0≤rate:=by dsimp [rate,referenceRate];positivity [E.width]
  have lim:=form.trans ((mul_le_mul_of_nonneg_right ch rp).trans_eq (cancel_count n s h E.positive F.low _))
  simp only [pairWeight,Finset.sum_add_distrib]
  exact (add_le_add compare lim).trans_eq (add_div ..).symm

/-- The families in the cover may overlap. The separate same-line diagonal
has zero physical mass; its independent mass is charged once per line. -/
theorem covered_budget {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (sized : (desired r).card=prescribed r) (cap : (desired r).card+4≤(B n)^10001)
    (clean : ∀i p,(r i).first=some p→(r i).second≠some p) (L : List (Family n (desired r))) (Y : Finset (∀i,Entry (r i)))
    (nonzero : ∀u∈Y,coefficient r u≠0)
    (cover : ∀u∈Y,(∃i,u∈meet r i i false true) ∨ ∃f∈L,∃w∈f.witnesses,w⊆needed r u) :
    ∑u∈Y,pairWeight E r u≤((Fintype.card ι+L.length:ℕ):ℚ)*
      ((actualRate E.H (Fintype.card ι) (prescribed r)+referenceRate E.H (Fintype.card ι))/(n:ℚ)^(prescribed r+1)) := by
  let denom:=(n:ℚ)^(prescribed r+1)
  let rate:=(actualRate E.H (Fintype.card ι) (prescribed r)+referenceRate E.H (Fintype.card ι))/denom
  let test (a : ι ⊕ Fin L.length) (u : ∀j,Entry (r j)) : Prop:=match a with
    | .inl i=>u∈meet r i i false true
    | .inr i=>∃w∈(L.get i).witnesses,w⊆needed r u
  have hits u (hu : u∈Y) : ∃a∈(Finset.univ:Finset (ι ⊕ Fin L.length)),test a u:=by
    rcases cover u hu with ⟨i,hi⟩|⟨f,hf,hit⟩
    · exact ⟨.inl i,Finset.mem_univ _,hi⟩
    · obtain ⟨i,hi⟩:=List.mem_iff_get.mp hf;refine ⟨.inr i,Finset.mem_univ _,?_⟩
      change ∃w∈(L.get i).witnesses,w⊆needed r u
      rw [hi];exact hit
  have pos u : 0≤pairWeight E r u:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  let piece a := @Finset.filter _ (test a) (fun u=>Classical.propDecidable _) Y
  have splitMem a u (hu : u∈piece a) : u∈Y ∧ test a u :=
    (@Finset.mem_filter _ (test a) (fun t=>Classical.propDecidable _) Y u).mp hu
  have pay (a : ι ⊕ Fin L.length) (_ : a∈Finset.univ) : ∑u∈piece a,pairWeight E r u≤rate:=by
    cases a with
    | inr i=>
      exact family_budget E r hd α β sized cap (L.get i) (piece (.inr i))
        (fun u hu=>nonzero u (splitMem (.inr i) u hu).1) (fun u hu=>(splitMem (.inr i) u hu).2)
    | inl i=>
      have sub : piece (.inl i)⊆meet r i i false true := fun u hu=>(splitMem (.inl i) u hu).2
      apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun u _ _=>pos u)).trans
      have elim:=diagonal_residual E r i α.1 α.2 β.1 β.2 hd (clean i)
      simp only [pairWeight,Finset.sum_add_distrib,elim.1,zero_add]
      apply elim.2.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have a0 : 0≤actualRate E.H (Fintype.card ι) (prescribed r) :=by unfold actualRate SecondGraph.W;positivity [E.width]
      have b1 : (1:ℚ)≤25^(Fintype.card ι):=one_le_pow₀ (by norm_num)
      exact (le_mul_of_one_le_left (by positivity [E.width]) b1).trans (le_add_of_nonneg_left a0)
  have done:=record_union_cost Y Finset.univ test (pairWeight E r) pos hits rate pay
  simpa only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin] using done

end
end NoFourCircle.HostFrozenLine.Local
