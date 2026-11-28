import NoFourOnACircleV3_2_CrossingReference
import NoFourOnACircleV3_2_CrossingProfiles

/-! # All frozen, free and mixed-label profiles of a transversal crossing -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource RegularDensity TwoColourPopulation PaperScale ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def unpaid {α : Type*} (r f : Option α) := if r.isSome then none else f

def freeSlot {n} (r : Demand n) (a : Bool) := (if a then r.second else r.first).isNone.toNat

def freshPins {ι : Type*} {n} (r : ι→Demand n) (f : ∀i,Entry (r i)) (k : ι) : Entry (r k) :=
  (unpaid (r k).first (f k).1,unpaid (r k).second (f k).2)

private theorem arity_unpaid {ι : Type*} [Fintype ι] [DecidableEq ι] {n} (r : ι→Demand n) (i j : ι) (ij : i≠j) (a b : Bool)
    (z : GridPoint) (zi : z∈line n (r i).d (r i).p) (zj : z∈line n (r j).d (r j).p) :
    arity r (freshPins r (crossingPins r i j a b z))=freeSlot (r i) a+freeSlot (r j) b := by
  let e:=freshPins r (crossingPins r i j a b z)
  have idle {α : Type} (x : Option α) : unpaid x none=none := by cases x <;> rfl
  have cost {α : Type} (x : Option α) (z' : α) : (unpaid x (some z')).toList.length=x.isNone.toNat := by cases x <;> rfl
  have eq k : size (e k).1 (e k).2=(if k=i then freeSlot (r i) a else 0)+(if k=j then freeSlot (r j) b else 0) := by
    by_cases hi : k=i
    · subst k;cases a <;> simp [e,freshPins,crossingPins,tagged,ij,pinAt,zi,size,idle,cost,freeSlot]
    by_cases hj : k=j
    · subst k;cases b <;> simp [e,freshPins,crossingPins,tagged,ij.symm,pinAt,zj,size,idle,cost,freeSlot]
    · simp [e,freshPins,crossingPins,hi,hj,size,idle]
  change arity r e=_;rw [dimension];simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The independent sum pays a new site factor for each selected slot which
was not already specified in that slot. A pin on a third line, even at the
same grid coordinate, does not replace either of these occurrences. -/
theorem formal_any_crossing {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0) :
    ∑u∈meet r i j a b,|coefficient r u*formalEntry α β H r u| ≤
      (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+(freeSlot (r i) a+freeSlot (r j) b)) := by
  classical
  let U:=meet r i j a b
  by_cases non : U.Nonempty
  · obtain ⟨u0,h0⟩:=non
    obtain ⟨z,hi,hj⟩:=(Finset.mem_filter.mp h0).2.2.2
    have line' {s : Demand n} {u : Entry s} {t} (h : z∈markedSites t u) : z∈line n s.d s.p := by
      have lies {v : Option (line n s.d s.p)} (g : z∈points v) : z∈line n s.d s.p := by obtain ⟨x,_,rfl⟩:=List.mem_map.mp g;exact x.property
      cases t with
      | false => exact lies h
      | true => exact lies h
    have zi:=line' hi;have zj:=line' hj
    let f:=crossingPins r i j a b z
    let e:=freshPins r f
    have ij : i≠j:=by rintro rfl;exact det (by ring)
    have matches' (u) (hu : u∈U) : pinsMatch f u := by
      intro k;have required:=intersection_identifies r i j a b det z zi zj u hu
      by_cases same : k=i
      · subst k;simpa only [f,crossingPins,if_pos rfl] using pin_works required.1
      by_cases same' : k=j
      · subst k;simpa only [f,crossingPins,if_neg ij.symm,if_pos rfl] using pin_works required.2
      · simp [f,crossingPins,same,same',pinsOption]
    have clean {α : Type} (t f : Option α) : ∀x,t=some x→unpaid t f≠some x := by intro x h;subst t;simp [unpaid]
    have good {α : Type} (t f u : Option α) (h : pinsOption f u) : pinsOption (unpaid t f) u := by
      cases t with
      | none => exact h
      | some x => simp [unpaid,pinsOption]
    have val:=formal_fixed r α β H ap a1 bp b1 hp np nz e (fun k=>⟨clean _ _,clean _ _⟩) U
      (fun u hu k=>⟨good _ _ _ (matches' u hu k).1,good _ _ _ (matches' u hu k).2⟩)
    simpa only [e,f,arity_unpaid r i j ij a b z zi zj] using val
  · rw [show meet r i j a b=∅ from Finset.not_nonempty_iff_eq_empty.mp non,Finset.sum_empty]
    have hh:=hp.le;positivity

end
end NoFourCircle.FrozenLine
