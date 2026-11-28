import NoFourOnACircleV3_2_TableProfileWitness
import NoFourOnACircleV3_2_SharedTrialResponse
import NoFourOnACircleV3_2_SharedLineFamily

/-! # On two retained roots all unintended bisector coincidences have a free endpoint -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open PaperScale FrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def corners (p z q w : Site) (k : Corner) := if k.1 then (if k.2 then w else q) else (if k.2 then z else p)

def charged {r n p q U V} (P F : @Table r n p q U V) :=
  ∃(holes : Finset Corner) (addr : Corner→Option (Slots p q U V)) (anchor : Corner→Site),
    holes.Nonempty ∧ (∀k,anchor k∈anchorPool p q (desired (demands n p q U V P))) ∧ profileHit P F holes addr anchor

private theorem forget_pool {r n p q U V} (P F : @Table r n p q U V) I
    (h : ∃(holes : Finset Corner) (addr : Corner→Option (Slots p q U V)) (anchor : Corner→Site),
      holes.Nonempty ∧ holes⊆I ∧ (∀k,anchor k∈anchorPool p q (desired (demands n p q U V P))) ∧ profileHit P F holes addr anchor) :
    charged P F :=by obtain ⟨h,a,b,ne,_,u,v⟩:=h;exact ⟨h,a,b,ne,u,v⟩

/-- Charge every accidental collision across distinct roots, provided that
one of the two named partner sites is outside the pins. -/
theorem charge_cross {r n p q U V} (P F : @Table r n p q U V) (z w : Site)
    (pq : p≠q) (sz : sourced F p z) (sw : sourced F q w) (ax : ProbeGraph.axisOf p z=ProbeGraph.axisOf q w)
    (fresh : z∉desired (demands n p q U V P) ∨ w∉desired (demands n p q U V P)) : charged P F :=by
  let I : Finset Corner:={(false,true),(true,true)}
  let v:=corners p z q w
  have zw:=double_query_distinct pq ax
  apply forget_pool P F I
  apply profile_witness P F v I ax
  · rintro ⟨a,b⟩ h ⟨s,t⟩ g eq
    cases a <;> cases b <;> cases s <;> cases t <;> simp_all [I,v,corners,eq_comm]
  · intro k hk
    rcases Finset.mem_insert.mp hk with e|h
    · subst k;exact sourced_label F sz
    · obtain rfl:=Finset.mem_singleton.mp h;exact sourced_label F sw
  · rintro ⟨a,b⟩ h;cases a <;> cases b <;> simp_all [I,v,corners]
  · rcases fresh with f|f
    · exact ⟨(false,true),by decide,f⟩
    · exact ⟨(true,true),by decide,f⟩

/-- On a regular reflected pair the only coincidence with two forced
partners is the compulsory shared axis. -/
theorem cross_axis_or_compulsory {c n} {e f : Chord} {U V} (E : Construction c n)
    (P F : @Table (R n) n e.1 f.1 U V) (reg : ¬Exceptional (inventory (R n)).toFinset e f)
    (pins : desired (demands n e.1 f.1 U V P)⊆{e.2,f.2}) (z w : Site) (sz : sourced F e.1 z) (sw : sourced F f.1 w)
    (ax : ProbeGraph.axisOf e.1 z=ProbeGraph.axisOf f.1 w) : (z=e.2 ∧ w=f.2) ∨ charged P F :=by
  by_cases forced:z=e.2 ∧ w=f.2
  · exact Or.inl forced
  apply Or.inr;apply charge_cross P F z w (fun h=>reg ⟨false,false,Or.inl h⟩) sz sw ax
  by_contra! both
  have a:=pins both.1;have b:=pins both.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  obtain ⟨i,si⟩:=sz;obtain ⟨j,sj⟩:=sw
  have zi:= (read_mark E F e.1 i z si).2
  have wj:= (read_mark E F f.1 j w sj).2
  have zf:z≠f.2:=by rintro rfl;exact regular_endpoints reg false true i zi
  have we:w≠e.2:=by rintro rfl;exact regular_endpoints reg true false j ((intercept_iff ..).mp ((intercept_iff ..).mpr wj).symm)
  tauto

/-- The frozen-line deletion already removed every all-pinned coincidence. -/
theorem cross_frozen_line {r n p q U V} (P F : @Table r n p q U V) (M : Finset Site) (b : Index r)
    (along : aligned (direction r b) p q=true) (marks : ∀u∈M,aligned (direction r b) p u=true)
    (reg : ¬TwoLineRoots.bad M p q) (pins : desired (demands n p q U V P)⊆M)
    (z w : Site) (sz : sourced F p z) (sw : sourced F q w) (ax : ProbeGraph.axisOf p z=ProbeGraph.axisOf q w) :
    charged P F :=by
  obtain ⟨pq,_,_,_,_,dis⟩:=frozen_line_roots p q M b along marks reg
  apply charge_cross P F z w pq sz sw ax
  by_contra! both
  exact Finset.disjoint_left.mp dis (Finset.mem_image_of_mem _ (pins both.1)) (ax.symm ▸Finset.mem_image_of_mem _ (pins both.2))

/-- For a query already occupied by the prescribed table, either a
candidate root is itself an old mark, or the table is captured by the same
bounded list of nonempty profiles. This also covers formal diagonal entries. -/
theorem charge_occupied {n p q U V} (P F : @Table (R n) n p q U V) (C : Finset Axis)
    (src : ∀a∈C,query F a) (two : (desired (demands n p q U V P)).card≤2)
    (bad : let r:=demands n p q U V F
      ¬freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList) :
    (∃x tag,(x=p ∨x=q) ∧ labelled F tag x) ∨ charged P F :=by
  obtain ⟨x,z,u,v,roots,sz,hu,hv,ax,exception⟩:=occupied_table_witness F C src _ two bad
  rcases exception with (xu|xv)|⟨zu,zv,uv,fresh⟩
  · exact Or.inl ⟨x,false,roots,xu.symm ▸hu⟩
  · exact Or.inl ⟨x,true,roots,xv.symm ▸hv⟩
  · apply Or.inr
    let I : Finset Corner:={(false,true),(true,false),(true,true)}
    let y:=corners x z u v
    apply forget_pool P F I;apply profile_witness P F y I ax
    · rintro ⟨a,b⟩ h ⟨s,t⟩ g eq
      cases a <;> cases b <;> cases s <;> cases t <;> simp_all [I,y,corners,eq_comm]
    · intro k hk
      rcases Finset.mem_insert.mp hk with e|h
      · subst k;exact sourced_label F sz
      rcases Finset.mem_insert.mp h with e|h
      · subst k;exact ⟨false,hu⟩
      · obtain rfl:=Finset.mem_singleton.mp h;exact ⟨true,hv⟩
    · rintro ⟨a,b⟩ h;cases a <;> cases b <;> simp_all [I,y,corners]
    · rcases fresh with h|h|h
      · exact ⟨(false,true),by decide,h⟩
      · exact ⟨(true,false),by decide,h⟩
      · exact ⟨(true,true),by decide,h⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
