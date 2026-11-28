import NoFourOnACircleV3_2_FixedReference

/-! # The same multiple-mark crossing in the independent half of the residual -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A further pin is put into the selected coordinate of a two-label line. -/
def tagged {α : Type*} (t : Bool) (v : Option α) : Option α×Option α := if t then (none,v) else (v,none)

def pinAt (L : Finset GridPoint) (z : GridPoint) : Option L := if h : z∈L then some ⟨z,h⟩ else none

def crossingPins {ι : Type*} [DecidableEq ι] {n} (r : ι→Demand n) (i j : ι) (a b : Bool) (z : GridPoint) (k : ι) : Entry (r k) :=
  if k=i then tagged a (pinAt (line n (r k).d (r k).p) z) else if k=j then tagged b (pinAt (line n (r k).d (r k).p) z) else (none,none)

private theorem selected {n} {s : Demand n} {u : Entry s} {tag z} (h : z∈markedSites tag u) : z∈line n s.d s.p := by
  have lies (v : Option (line n s.d s.p)) (g : z∈points v) : z∈line n s.d s.p :=by obtain ⟨p,_,rfl⟩:=List.mem_map.mp g;exact p.property
  cases tag with
  | false=>exact lies _ h
  | true=>exact lies _ h

theorem pin_works {n} {s : Demand n} {u : Entry s} {a z} (h : z∈markedSites a u) :
    let v:=tagged a (pinAt (line n s.d s.p) z)
    pinsOption v.1 u.1∧pinsOption v.2 u.2 := by
  have same (v : Option (line n s.d s.p)) (on : z∈points v) : pinsOption (pinAt (line n s.d s.p) z) v := by
    cases v with
    | none => simp [points] at on
    | some y => have eq : z=y.val:=by simpa [points] using on
                subst z;simp [pinAt,y.property,pinsOption]
  cases a with
  | false => exact ⟨same _ h,by simp [pinsOption,tagged]⟩
  | true => exact ⟨by simp [pinsOption,tagged],same _ h⟩

private theorem pin_arity {ι : Type*} [Fintype ι] [DecidableEq ι] {n} (r : ι→Demand n) (i j : ι) (ij : i≠j) (a b : Bool)
    (z : GridPoint) (zi : z∈line n (r i).d (r i).p) (zj : z∈line n (r j).d (r j).p) : arity r (crossingPins r i j a b z)=2 := by
  rw [dimension]
  have eq (k : ι) : size (crossingPins r i j a b z k).1 (crossingPins r i j a b z k).2=(if k=i then 1 else 0)+(if k=j then 1 else 0) := by
    by_cases x : k=i
    · subst k;cases a <;> simp [crossingPins,tagged,ij,pinAt,zi,size]
    by_cases y : k=j
    · subst k;cases b <;> simp [crossingPins,tagged,ij.symm,pinAt,zj,size]
    · simp [crossingPins,x,y,size]
  simp [eq,Finset.sum_add_distrib]

theorem formal_crossing {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0)
    (fresh : ∀p∈line n (r i).d (r i).p∩line n (r j).d (r j).p,loc p∉desired r) :
    ∑u∈meet r i j a b,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+2) := by
  classical
  let U:=meet r i j a b
  have up : 0≤(4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+2):=by have hn:=hp.le;positivity
  by_cases non : U.Nonempty
  · obtain ⟨u0,h0⟩:=non
    obtain ⟨z,zi,zj⟩:=(Finset.mem_filter.mp h0).2.2.2
    have iz:=selected zi;have jz:=selected zj
    let e:=crossingPins r i j a b z
    have ij : i≠j:=by rintro rfl;exact det (by ring)
    have determine {u : ∀k,Entry (r k)} (hu : u∈U) : z∈markedSites a (u i) ∧ z∈markedSites b (u j) := by
      obtain ⟨v,vi,vj⟩:=(Finset.mem_filter.mp hu).2.2.2
      have unique : v=z :=line_intersection_unique (d:=(r i).d) (e:=(r j).d) (p:=(r i).p) (q:=(r j).p) det
        (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (selected vi))).2) (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp iz)).2)
        (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (selected vj))).2) (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp jz)).2)
      simpa only [unique] using And.intro vi vj
    have hits (u) (hu : u∈U) : pinsMatch e u := by
      intro k;by_cases hi : k=i
      · subst k;simpa only [e,crossingPins,if_pos rfl] using pin_works (determine hu).1
      by_cases hj : k=j
      · subst k;simpa only [e,crossingPins,if_neg ij.symm,if_pos rfl] using pin_works (determine hu).2
      · simp [e,crossingPins,hi,hj,pinsOption]
    have dis (k : ι) : (∀x,(r k).first=some x→(e k).1≠some x) ∧ (∀x,(r k).second=some x→(e k).2≠some x) := by
      have zf:=fresh z (Finset.mem_inter.mpr ⟨iz,jz⟩)
      have lies (x : line n (r k).d (r k).p) (h : (e k).1=some x ∨ (e k).2=some x) : x.val=z := by
        dsimp only [e,crossingPins,tagged,pinAt] at h
        split_ifs at h <;> simp_all <;> exact (congrArg Subtype.val h).symm
      constructor
      · intro x rx extra;apply zf;apply (needed_iff r _ _).mpr
        exact ⟨k,x.val,List.mem_append_left _ (by simp [points,rx]),congrArg loc (lies x (Or.inl extra))⟩
      · intro x rx extra;apply zf;apply (needed_iff r _ _).mpr
        exact ⟨k,x.val,List.mem_append_right _ (by simp [points,rx]),congrArg loc (lies x (Or.inr extra))⟩
    have v:=formal_fixed r α β H ap a1 bp b1 hp np nz e dis U hits
    simpa only [e,pin_arity r i j ij a b z iz jz] using v
  · simpa [show meet r i j a b=∅ from Finset.not_nonempty_iff_eq_empty.mp non] using up

end
end NoFourCircle.FrozenLine
