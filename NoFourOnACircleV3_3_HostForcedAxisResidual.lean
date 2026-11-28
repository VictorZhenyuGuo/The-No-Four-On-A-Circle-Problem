import NoFourOnACircleV3_3_HostAxisSlotWitness
import NoFourOnACircleV3_3_HostExtraPins

/-! # The full independent residual of newly forced queried axes -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

private def twoPins {ι : Type*} [DecidableEq ι] {n host} (r : ι→Demand n host) (i j : ι)
    (x : line n host (r i).d (r i).p) (y : line n host (r j).d (r j).p) (k : ι) : Entry (r k) :=
  let L:=line n host (r k).d (r k).p
  (if k=i then unpaid (r k).first (pinAt L x.val) else none, if k=j then unpaid (r k).second (pinAt L y.val) else none)

private theorem pair_fixed {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι)
    (x : line n host (r i).d (r i).p) (y : line n host (r j).d (r j).p)
    (U : Finset (∀k,Entry (r k))) (hit : ∀u∈U,(u i).1=some x ∧ (u j).2=some y) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+
      ((r i).first.isNone.toNat+(r j).second.isNone.toNat)) := by
  classical
  let p:=twoPins r i j x y
  have cost {α : Type} (s : Option α) (x : α) : (unpaid s (some x)).toList.length=s.isNone.toNat:=by cases s <;> rfl
  have d1 k : (p k).1.toList.length=if k=i then (r i).first.isNone.toNat else 0:=by
    by_cases h : k=i
    · subst k;simp [p,twoPins,pinAt,x.property,cost]
    · simp [p,twoPins,h]
  have d2 k : (p k).2.toList.length=if k=j then (r j).second.isNone.toNat else 0:=by
    by_cases h : k=j
    · subst k;simp [p,twoPins,pinAt,y.property,cost]
    · simp [p,twoPins,h]
  have dim : arity r p=(r i).first.isNone.toNat+(r j).second.isNone.toNat:=by
    rw [dimension];simp only [size,d1,d2,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have clean k : (∀v,(r k).first=some v→(p k).1≠some v) ∧ (∀v,(r k).second=some v→(p k).2≠some v):=by
    constructor <;> intro v h <;> simp [p,twoPins,h,unpaid]
  apply (formal_fixed r α β H ap a1 bp b1 hp np nz p clean U ?_).trans_eq (by rw [dim])
  intro u hu k
  constructor
  · by_cases h : k=i
    · subst k;simp [p,twoPins,unpaid,pinAt,x.property,pinsOption,(hit u hu).1]
    · simp [p,twoPins,h,pinsOption]
  · by_cases h : k=j
    · subst k;simp [p,twoPins,unpaid,pinAt,y.property,pinsOption,(hit u hu).2]
    · simp [p,twoPins,h,pinsOption]

theorem record_union_cost {ι α : Type*} (U : Finset α) (W : Finset ι) (P : ι→α→Prop) (w : α→ℚ)
    (pos : ∀u,0≤w u) (hit : ∀u∈U,∃i∈W,P i u) (rate : ℚ) (per : ∀i∈W,∑u∈U.filter (P i),w u≤rate) :
    ∑u∈U,w u≤W.card*rate := by
  classical
  let f i u:=if P i u then w u else 0
  have bound u (hu : u∈U) : w u≤∑i∈W,f i u:=by
    obtain ⟨i,hi,act⟩:=hit u hu
    apply (show w u=f i u by simp [f,act]).le.trans
    exact Finset.single_le_sum (s:=W) (f:=fun i=>f i u) (fun i _=>by dsimp only [f];split;apply pos;rfl) hi
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun i hi=>by simpa only [f,Finset.sum_filter] using per i hi)).trans_eq (by simp)

theorem axis_pair_residual {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (A : Finset Axis) (i j : ι) (U : Finset (∀k,Entry (r k)))
    (hit : ∀u∈U,∃e∈endpointPairs (r i) (r j) A,(u i).1=some e.1 ∧ (u j).2=some e.2 ∧
      ((r i).first=none ∨ (r j).second=none)) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ A.card*((4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+1)) := by
  let W:=endpointPairs (r i) (r j) A
  let P (e : line n host (r i).d (r i).p×line n host (r j).d (r j).p) (u : ∀k,Entry (r k)) := (u i).1=some e.1 ∧ (u j).2=some e.2
  let rate:=(4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+((r i).first.isNone.toNat+(r j).second.isNone.toNat))
  have hH : 0≤H:=by linarith
  have r0 : 0≤rate:=by dsimp only [rate];positivity
  by_cases live : U.Nonempty
  · obtain ⟨v,hv⟩:=live
    obtain ⟨_,_,_,_,free⟩:=hit v hv
    have b:=record_union_cost U W P (fun u=>|coefficient r u*formalEntry α β H r u|) (fun _=>abs_nonneg _)
      (fun u hu=>by obtain ⟨e,he,old,new,_⟩:=hit u hu;exact ⟨e,he,old,new⟩) rate
      (fun e _=>by
        apply pair_fixed r α β H ap a1 bp b1 hp np nz i j e.1 e.2
        intro u hu
        have cu : P e u := ((@Finset.mem_filter _ (P e) (fun t=>Classical.propDecidable (P e t)) U u).mp hu).2
        exact cu)
    have c:=endpoint_count (r i) (r j) (nz i) (nz j) A
    apply b.trans
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr c) r0).trans_eq
    have n0 : (n:ℚ)≠0:=by exact_mod_cast np.ne'
    dsimp only [rate]
    cases rx : (r i).first <;> cases ry : (r j).second <;> simp [rx,ry,pow_add] at free ⊢
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp live,Finset.sum_empty];positivity

/-- Every positive record demand assignment starts with a free query. All
expansions which newly occupy some queried axis, including pairs of slots on
the same line, together lose a factor of at most m² |A| / n. -/
theorem forced_axis_residual {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (A : Finset Axis)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    let U:=Finset.univ.filter (fun u : ∀k,Entry (r k)=>coefficient r u≠0 ∧ ¬freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList)
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ (Fintype.card ι:ℚ)^2*A.card*((4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+1)) := by
  intro U;classical
  let P (ij : ι×ι) (u : ∀k,Entry (r k)) := ∃e∈endpointPairs (r ij.1) (r ij.2) A,(u ij.1).1=some e.1 ∧
    (u ij.2).2=some e.2 ∧ ((r ij.1).first=none ∨ (r ij.2).second=none)
  apply (record_union_cost U Finset.univ P (fun u=>|coefficient r u*formalEntry α β H r u|) (fun _=>abs_nonneg _)
    (fun u hu=>by
      obtain ⟨nz,fr⟩:=(Finset.mem_filter.mp hu).2
      obtain ⟨i,j,h⟩:=uncovered_slots r u A nz initial fr
      exact ⟨(i,j),Finset.mem_univ _,h⟩) _
    (fun ij _=>by
      apply axis_pair_residual r α β H ap a1 bp b1 hp np nz A ij.1 ij.2
      intro u hu
      have cu : P ij u := ((@Finset.mem_filter _ (P ij) (fun t=>Classical.propDecidable (P ij t)) U u).mp hu).2
      exact cu)).trans_eq
  simp [Fintype.card_prod,pow_two,mul_assoc]

end
end NoFourCircle.HostFrozenLine
