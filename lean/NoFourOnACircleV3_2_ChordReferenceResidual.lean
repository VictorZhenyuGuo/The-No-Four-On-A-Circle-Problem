import NoFourOnACircleV3_2_ChordResidual
import NoFourOnACircleV3_2_CrossingAll

/-! # Independent contribution of two free chords with the same axis -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def chordPins {ι : Type*} [DecidableEq ι] {n} (r : ι→Demand n) (i j : ι) (z : ChordPair) (k : ι) : Entry (r k) :=
  let L:=line n (r k).d (r k).p
  if k=i then (pinAt L z.1.1,pinAt L z.1.2) else if k=j then (pinAt L z.2.1,pinAt L z.2.2) else (none,none)

private theorem pin_value {L : Finset GridPoint} {z : GridPoint} {x : L} (h : pinAt L z=some x) : x.val=z := by
  unfold pinAt at h;split at h
  · exact (congrArg Subtype.val (Option.some.inj h)).symm
  · simp at h

private theorem chosen_pin {n d p} {u : Option (line n d p)} {z : GridPoint} (h : z∈points u) : pinsOption (pinAt (line n d p) z) u := by
  cases u with
  | none=>simp [points] at h
  | some y=>have eq : z=y.val:=by simpa [points] using h
            subst z;simp [pinAt,y.property,pinsOption]

private theorem per_chord {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (ij : i≠j) (z : ChordPair) (hz : z∈chordPairs r i j)
    (U : Finset (∀k,Entry (r k))) (hit : ∀u∈U,chosenChord (u i) z.1 ∧ chosenChord (u j) z.2) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+4) := by
  classical
  let e:=chordPins r i j z
  have shape:=Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  have onI:=Finset.mem_product.mp shape.1
  have onJ:=Finset.mem_product.mp shape.2
  have dim : arity r e=4:=by
    rw [dimension]
    have localDim k : size (e k).1 (e k).2=(if k=i then 2 else 0)+(if k=j then 2 else 0) := by
      by_cases hi : k=i
      · subst k;simp [e,chordPins,pinAt,onI.1,onI.2,ij,size]
      by_cases hj : k=j
      · subst k;simp [e,chordPins,pinAt,onJ.1,onJ.2,ij.symm,size]
      · simp [e,chordPins,hi,hj,size]
    simp [localDim,Finset.sum_add_distrib]
  have site k (x : line n (r k).d (r k).p) (h : (e k).1=some x ∨ (e k).2=some x) : loc x.val∈chordSites z := by
    by_cases hi : k=i
    · subst k;simp only [e,chordPins] at h
      rcases h with h|h
      · simp [chordSites,pin_value h]
      · simp [chordSites,pin_value h]
    by_cases hj : k=j
    · subst k;simp only [e,chordPins,if_neg ij.symm] at h
      rcases h with h|h
      · simp [chordSites,pin_value h]
      · simp [chordSites,pin_value h]
    · simp [e,chordPins,hi,hj] at h
  have demand k (x : line n (r k).d (r k).p) (h : (r k).first=some x ∨ (r k).second=some x) : loc x.val∈desired r := by
    apply (needed_iff r _ _).mpr;refine ⟨k,x.val,?_,rfl⟩
    rcases h with h|h
    · exact List.mem_append_left _ (by simp [points,h])
    · exact List.mem_append_right _ (by simp [points,h])
  have dis:=Finset.disjoint_left.mp (Finset.mem_filter.mp hz).2.2.1
  have fresh k : (∀x,(r k).first=some x→(e k).1≠some x) ∧ (∀x,(r k).second=some x→(e k).2≠some x) :=
    ⟨fun x h h'=>dis (demand k x (Or.inl h)) (site k x (Or.inl h')),
     fun x h h'=>dis (demand k x (Or.inr h)) (site k x (Or.inr h'))⟩
  apply (formal_fixed r α β H ap a1 bp b1 hp np nz e fresh U ?_).trans_eq (by rw [dim])
  intro u hu k
  obtain ⟨hi,hj⟩:=hit u hu
  by_cases x : k=i
  · subst k;exact ⟨by simpa only [e,chordPins,if_pos rfl] using chosen_pin hi.1, by simpa only [e,chordPins,if_pos rfl] using chosen_pin hi.2⟩
  by_cases y : k=j
  · subst k;exact ⟨by simpa only [e,chordPins,if_neg ij.symm,if_pos rfl] using chosen_pin hj.1, by simpa only [e,chordPins,if_neg ij.symm,if_pos rfl] using chosen_pin hj.2⟩
  · simp [e,chordPins,x,y,pinsOption]

/-- Absolute sum over the very same four-free-endpoint irregular record entries
as the physical estimate. All coordinates on all remaining lines are summed. -/
theorem formal_chord_residual {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (ij : i≠j) :
    ∑u∈chordTerms r i j,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+1) := by
  let U:=chordTerms r i j
  let Z:=chordPairs r i j
  let V (z : ChordPair):=U.filter (fun u=>chosenChord (u i) z.1 ∧ chosenChord (u j) z.2)
  let A u:=|coefficient r u*formalEntry α β H r u|
  let f (z : ChordPair) (u : ∀k,Entry (r k)):=if chosenChord (u i) z.1 ∧ chosenChord (u j) z.2 then A u else 0
  let rate:=(4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+4)
  have localRate z (hz : z∈Z) : (∑u∈U,f z u)≤rate:=by
    simpa only [V,Finset.sum_filter,f,A,rate] using per_chord r α β H ap a1 bp b1 hp np nz i j ij z hz (V z) (fun u hu=>(Finset.mem_filter.mp hu).2)
  have count_one u (hu : u∈U) : A u≤∑z∈Z,f z u:=by
    obtain ⟨z,hz,one,two⟩:=(Finset.mem_filter.mp hu).2.2.2
    apply (show A u=f z u by simp [f,one,two]).le.trans
    exact Finset.single_le_sum (s:=Z) (f:=fun v=>f v u) (fun v _=>by dsimp only [f];split;exact abs_nonneg _;rfl) hz
  have h0 : 0≤rate:=by have hh:=hp.le;unfold rate;positivity
  have hn : (n:ℚ)≠0:=by exact_mod_cast np.ne'
  change (∑u∈U,A u)≤_
  apply (Finset.sum_le_sum count_one).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum localRate).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast chord_count r i j nz : (Z.card:ℚ)≤(n:ℚ)^3) h0).trans_eq
  dsimp only [rate];simp only [pow_add];field_simp

end
end NoFourCircle.FrozenLine
