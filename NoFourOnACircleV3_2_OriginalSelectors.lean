import NoFourOnACircleV3_2_SelectorProducts

/-! # Original indexed ordinary tests, with no duplicate line-and-label requests -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def oneSelectors {r} (p : Site) (b : Direction) (D : List (Index r)) :=
  D.flatMap (fun i=>if keepForced b (direction r i) then [] else [Selector.mk p i false,Selector.mk p i true])

theorem member_selector {r} (p : Site) (b : Direction) (D : List (Index r)) (s : Selector r) :
    s∈oneSelectors p b D ↔s.root=p ∧ s.i∈D ∧ keepForced b (direction r s.i)=false := by
  constructor
  · intro h;obtain ⟨i,hi,inside⟩:=List.mem_flatMap.mp h
    cases keep:keepForced b (direction r i) with
    | true=>simp [keep] at inside
    | false=>simp only [keep,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at inside
             rcases inside with rfl|rfl <;> exact ⟨rfl,hi,keep⟩
  · rintro ⟨same,on,ordinary⟩;apply List.mem_flatMap.mpr;refine ⟨s.i,on,?_⟩
    cases s with | mk x i t=>change x=p at same;subst x;cases t <;> simp_all

theorem selector_nodup {r} (p : Site) (b : Direction) (D : List (Index r)) (nd : D.Nodup) :
    ((oneSelectors p b D).map ticket).Nodup := by
  induction D with
  | nil=>simp [oneSelectors]
  | cons i D ih=>
    obtain ⟨fresh,nD⟩:=List.nodup_cons.mp nd
    have no (t : Bool) : ticket (Selector.mk p i t)∉(oneSelectors p b D).map ticket :=by
      intro z;obtain ⟨s,hs,same⟩:=List.mem_map.mp z
      have id:s.i=i:=congrArg (fun k : Key r×Bool=>k.1.1) same
      exact fresh (id ▸((member_selector p b D s).mp hs).2.1)
    cases k:keepForced b (direction r i) with
    | true=>simpa [oneSelectors,k] using ih nD
    | false=>change (((if keepForced b (direction r i) then [] else [Selector.mk p i false,Selector.mk p i true])++oneSelectors p b D).map ticket).Nodup
             simp only [k,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
             exact ⟨⟨by intro e;exact Bool.noConfusion (congrArg Prod.snd e),no false⟩,no true,ih nD⟩

def allSelectors (r : ℕ) (e f : Chord) (b : Direction) :=
  oneSelectors e.1 b (List.finRange (inventory r).length)++oneSelectors f.1 b (List.finRange (inventory r).length)

theorem original_slots {r} (e f : Chord) (b : Direction) (m : Model) (inv : m.dirs=inventory r) :
    (allSelectors r e f b).map Selector.test=pairSlots m e f (keepForced b) (keepForced b) := by
  have part (p : Site) (D : List (Index r)) : (oneSelectors p b D).map Selector.test=remainingSlots p (keepForced b) (D.map (direction r)) := by
    induction D with
    | nil=>rfl
    | cons i D ih=>cases test:keepForced b (direction r i) <;> simpa [oneSelectors,remainingSlots,test,Selector.test] using ih
  have dirsEq : (List.finRange (inventory r).length).map (direction r)=inventory r :=by rw [List.finRange,List.map_ofFn];exact List.ofFn_get _
  simp [allSelectors,part,dirsEq,pairSlots,inv]

theorem ordinary_subset {r} {e f : Chord} (reg : ¬Exceptional (inventory r).toFinset e f) (b : Direction) (T : List (Selector r))
    (sub : T.Sublist (allSelectors r e f b)) :
    (T.map ticket).Nodup ∧ (∀s∈T,s.root=e.1 ∨ s.root=f.1) ∧ (∀s∈T,keepForced b (direction r s.i)=false) := by
  let D:=List.finRange (inventory r).length
  have dis : ((oneSelectors e.1 b D).map ticket).Disjoint ((oneSelectors f.1 b D).map ticket):=by
    intro z h v;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp h;obtain ⟨w,hw,same⟩:=List.mem_map.mp v
    obtain ⟨l,_,_⟩:=(member_selector e.1 b D s).mp hs
    obtain ⟨right,_,_⟩:=(member_selector f.1 b D w).mp hw
    have id :w.i=s.i:=congrArg (fun z : Key r×Bool=>z.1.1) same
    have offs : intercept (direction r w.i) w.root=intercept (direction r s.i) s.root:=congrArg (fun z : Key r×Bool=>z.1.2) same
    rw [l,right,id] at offs;exact regular_endpoints reg false false s.i ((intercept_iff ..).mp offs.symm)
  have nd :(allSelectors r e f b |>.map ticket).Nodup:=by
    rw [allSelectors,List.map_append,List.nodup_append'];exact ⟨selector_nodup _ _ _ (List.nodup_finRange _),selector_nodup _ _ _ (List.nodup_finRange _),dis⟩
  have get (s : Selector r) (hs : s∈T) :=List.mem_append.mp (sub.subset hs : s∈oneSelectors e.1 b D++oneSelectors f.1 b D)
  exact ⟨nd.sublist (sub.map _),fun s hs=>(get s hs).elim (fun z=>Or.inl ((member_selector _ _ _ _).mp z).1) (fun z=>Or.inr ((member_selector _ _ _ _).mp z).1),
    fun s hs=>(get s hs).elim (fun z=>((member_selector _ _ _ _).mp z).2.2) (fun z=>((member_selector _ _ _ _).mp z).2.2)⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
