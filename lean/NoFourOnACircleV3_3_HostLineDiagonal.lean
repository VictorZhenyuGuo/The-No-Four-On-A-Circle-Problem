import NoFourOnACircleV3_3_HostForcedAxisResidual

/-! # The two different label slots on one line selecting the same site -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer ThirdLayer
noncomputable section
attribute [local instance] Classical.propDecidable

theorem mixed_entry_zero {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (i j : ι) (a b : Bool) (different : a≠b) (u : ∀k,Entry (r k)) (hu : u∈meet r i j a b) :
    coefficient r u*trueEntry E r u=0 := by
  obtain ⟨p,f,g⟩:=(Finset.mem_filter.mp hu).2.2.2
  have first (k) (hk : p∈points (u k).1) : p∈totalFirst (patternBlocks r u):=
    List.mem_flatMap.mpr ⟨block (u k),List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hk⟩
  have second (k) (hk : p∈points (u k).2) : p∈totalSecond (patternBlocks r u):=
    List.mem_flatMap.mpr ⟨block (u k),List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hk⟩
  have impossible : ¬PaperCompatible n (R n) (totalFirst (patternBlocks r u)).toFinset (totalSecond (patternBlocks r u)).toFinset := by
    intro ok;cases a <;> cases b
    · exact different rfl
    · exact Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (first i f)) (List.mem_toFinset.mpr (second j g))
    · exact Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (first j g)) (List.mem_toFinset.mpr (second i f))
    · exact different rfl
  rw [trueEntry,show E.prob _ _=0 from HostPopulation.incompatible_zero E _ _ (fun h=>impossible h.1),mul_zero]

/-- The inner same-line diagonal, both in the genuine population and in the
independent reference. One or both labels may already be pinned on the line.
The two prescribed labels cannot already require the identical point. -/
theorem diagonal_residual {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (i : ι)
    (ap : 0≤E.α) (a1 : E.α≤1) (bp : 0≤E.β) (b1 : E.β≤1) (hd : ∀k,(r k).d∈dirs (R n))
    (clean : ∀p,(r i).first=some p → (r i).second≠some p) :
    (∑u∈meet r i i false true,|coefficient r u*trueEntry E r u|)=0 ∧
    (∑u∈meet r i i false true,|coefficient r u*formalEntry E.α E.β E.H r u|) ≤
      (4*E.H)^Fintype.card ι/(n:ℚ)^(prescribed r+1) := by
  let U:=meet r i i false true
  let trivialAxis : Axis:=fun _=>True
  have tr (q : Site) : ProbeGraph.axisOf q q=trivialAxis:=by funext p;simp [ProbeGraph.axisOf,trivialAxis]
  have extract {v : Option (line n host (r i).d (r i).p)} {q} (h : q∈points v) :
      ∃x : line n host (r i).d (r i).p,v=some x ∧ x.val=q:=by
    obtain ⟨x,hx,eq⟩:=List.mem_map.mp h;exact ⟨x,Option.mem_toList.mp hx,eq⟩
  have allowed {L : Type} [Fintype L] [DecidableEq L] (t : Option L) (x : L) (nz : sign t (some x)≠0) : x∈options t:=by
    cases t with
    | none=>exact Finset.mem_univ _
    | some y=>exact Finset.mem_singleton.mpr (by by_contra ne;exact nz (if_neg (Ne.symm ne)))
  have hits u (hu : u∈U) : ∃e∈endpointPairs (r i) (r i) {trivialAxis},
      (u i).1=some e.1 ∧ (u i).2=some e.2 ∧ ((r i).first=none ∨ (r i).second=none) := by
    obtain ⟨pos,_,q,hx,hy⟩:=(Finset.mem_filter.mp hu).2
    obtain ⟨x,old,ex⟩:=extract hx
    obtain ⟨y,new,ey⟩:=extract hy
    have xy : x=y:=Subtype.ext (ex.trans ey.symm)
    subst y
    have nz : coeff (r i) (u i)≠0:=fun h=>pos (Finset.prod_eq_zero (Finset.mem_univ i) h)
    rw [coeff,old,new] at nz
    have ox:=allowed (r i).first x (left_ne_zero_of_mul nz)
    have nx:=allowed (r i).second x (right_ne_zero_of_mul nz)
    refine ⟨(x,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ox,nx⟩,Finset.mem_singleton.mpr (tr _)⟩,old,new,?_⟩
    cases hx' : (r i).first with
    | none=>exact Or.inl rfl
    | some p=>
      cases hy' : (r i).second with
      | none=>exact Or.inr rfl
      | some e=>
        have xp : x=p:=by simpa [options,hx'] using ox
        have xe : x=e:=by simpa [options,hy'] using nx
        exact (clean x (xp ▸hx') (xe ▸hy')).elim
  have actual:=mixed_entry_zero E r i i false true (by decide)
  constructor
  · apply Finset.sum_eq_zero;intro u hu
    exact abs_eq_zero.mpr (actual u hu)
  · have ref:=axis_pair_residual r E.α E.β E.H ap a1 bp b1 E.width E.positive (fun k=>dirs_nonzero _ (hd k)) {trivialAxis} i i U hits
    simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using ref

end
end NoFourCircle.HostFrozenLine
