import NoFourOnACircleV3_2_CrossingAll
import NoFourOnACircleV3_2_TwoLineRoots
import NoFourOnACircleV3_2_TwoAxisRoots

/-! # Merging the compulsory line labels for the actual two-root policies -/
namespace NoFourCircle.ThirdLayer.RootSlots
open RootTestGeometry FirstSource SecondGeometry TwoColourPopulation PaperScale TwoAxisRoots AxisVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A tagged supporting line is determined by its canonical direction, its
integer intercept, and its layer. -/
def key (p : Site) (d : Direction) (tag : Bool) := (d,d.1*p.2-d.2*p.1,tag)

theorem key_eq (p q : Site) (d e : Direction) (a b : Bool) :
    key p d a=key q e b ↔ d=e ∧ a=b ∧ aligned d p q=true := by
  simp only [key,Prod.mk.injEq,aligned,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,h,c⟩;refine ⟨rfl,c,?_⟩;linarith only [h]
  · rintro ⟨rfl,c,h⟩;exact ⟨rfl,by linarith only [h],c⟩

private theorem symmetric' {d p q : Site} (h : aligned d p q=true) : aligned d q p=true := by
  simp only [aligned,decide_eq_true_eq] at h ⊢;linarith only [h]

private theorem slide {d p q u : Site} (h : aligned d p q=true) (g : aligned d p u=true) : aligned d q u=true := by
  simp only [aligned,decide_eq_true_eq] at h g ⊢;linarith only [h,g]

theorem unique_heading {r} {d e p q : Site} (hd : d∈FirstDirections.heavy r) (he : e∈FirstDirections.heavy r)
    (diff : p≠q) (f : aligned d p q=true) (g : aligned e p q=true) : d=e := by
  by_contra ne
  apply diff;apply point_inj
  exact line_intersection_unique (d:=point d) (e:=point e) (p:=point p) (q:=point p) (sub_ne_zero.mpr (FirstDirections.nonparallel hd he ne))
    (by simp [parallel]) (of_decide_eq_true f) (by simp [parallel]) (of_decide_eq_true g)

def root (flag : Bool) (p q : Site) := if flag then q else p

/-- Under the actual omissions in the common-line moment, the only repeated
line between the roots is the frozen line, once per label. Every other support
avoids every marked site of the frozen record. -/
theorem common_layout {r} (d : Direction) (hd : d∈FirstDirections.heavy r) (p q : Site) (M : Finset Site)
    (along : aligned d p q=true) (on : ∀x∈M,aligned d p x=true) (regular : ¬TwoLineRoots.bad M p q) :
    (∀e∈FirstDirections.heavy r,∀f∈FirstDirections.heavy r,∀a b,key p e a=key q f b ↔e=d ∧ f=d ∧ a=b) ∧
    (∀flag e,e∈FirstDirections.heavy r→∀x∈M,aligned e (root flag p q) x=true ↔ e=d) := by
  have neq : p≠q:=fun h=>regular (Or.inl h)
  have pn : p∉M:=fun h=>regular (Or.inr (Or.inl h))
  have qn : q∉M:=fun h=>regular (Or.inr (Or.inr (Or.inl h)))
  constructor
  · intro e he f _ a b;rw [key_eq];constructor
    · rintro ⟨rfl,tag,direction⟩;have ed:=unique_heading he hd neq direction along;exact ⟨ed,ed,tag⟩
    · rintro ⟨rfl,rfl,tag⟩;exact ⟨rfl,tag,along⟩
  · intro flag e he x hx
    have along' : aligned d (root flag p q) x=true:=by cases flag with | false=>exact on x hx | true=>exact slide along (on x hx)
    have distinct : root flag p q ≠ x := by
      cases flag with
      | false => change p≠x;exact fun eq=>pn (eq ▸hx)
      | true => change q≠x;exact fun eq=>qn (eq ▸hx)
    exact ⟨fun h=>unique_heading he hd distinct h along',fun eq=>eq ▸along'⟩

/-- In the retained two-root bisector sum no supporting line is repeated
between roots. Among the two forced reflected partners, a supporting line
can contain just its own partner, and only in the common chord direction. -/
theorem reflected_layout {r n} (d : Direction) (hd : d∈FirstDirections.heavy r) (a : Axis) (x y : Chord)
    (hx : x∈reflectedPairs (grid n) (aligned d) a) (hy : y∈reflectedPairs (grid n) (aligned d) a)
    (regular : ¬Exceptional (FirstDirections.heavy r) x y) :
    (∀e∈FirstDirections.heavy r,∀f a b,key x.1 e a≠key y.1 f b) ∧
    (∀i j e,e∈FirstDirections.heavy r→(aligned e (root i x.1 y.1) (root j x.2 y.2)=true ↔ i=j ∧ e=d)) := by
  have apart (i j : Bool) (e) (he : e∈FirstDirections.heavy r) : ¬aligned e (endpoint i x) (endpoint j y)=true :=
    fun f=>regular ⟨i,j,Or.inr ⟨e,he,f⟩⟩
  have xp := (mem_pairs _ _ _ _).mp hx;have yp:=(mem_pairs _ _ _ _).mp hy
  constructor
  · intro e he f tag tag' eq;exact apart false false e he ((key_eq ..).mp eq).2.2
  · intro i j e he
    cases i <;> cases j
    · exact ⟨fun h=>⟨rfl,unique_heading he hd xp.2.2.1 h xp.2.2.2.1⟩,fun h=>h.2 ▸xp.2.2.2.1⟩
    · exact ⟨fun h=>(apart false true e he h).elim,fun h=>Bool.noConfusion h.1⟩
    · exact ⟨fun h=>(apart true false e he (symmetric' h)).elim,fun h=>Bool.noConfusion h.1⟩
    · exact ⟨fun h=>⟨rfl,unique_heading he hd yp.2.2.1 h yp.2.2.2.1⟩,fun h=>h.2 ▸yp.2.2.2.1⟩

def occupied {c n} (E : Construction c n) (o : E.population.Ω) (tag : Bool) (z : Site) :=
  point z∈(if tag then (E.population.outcome o).2 else (E.population.outcome o).1)

theorem one_tag {c n} (E : Construction c n) (o : E.population.Ω) {a b : Bool} {z : Site} (p : occupied E o a z) (q : occupied E o b z) : a=b := by
  have leg:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support o
  cases a <;> cases b
  · rfl
  · exact (Finset.disjoint_left.mp leg.1 (List.mem_toFinset.mpr p) (List.mem_toFinset.mpr q)).elim
  · exact (Finset.disjoint_left.mp leg.1 (List.mem_toFinset.mpr q) (List.mem_toFinset.mpr p)).elim
  · rfl

/-- After the fixed tagged slots of the common record have been entered once,
no genuine old mark of a remaining slot can be a compulsory site. -/
theorem common_free_avoids {c n} (E : Construction c n) (o : E.population.Ω) (d : Direction) (hd : d∈FirstDirections.heavy (R n))
    (p q : Site) (M : Finset Site) (colour : Site→Bool) (along : aligned d p q=true) (on : ∀x∈M,aligned d p x=true)
    (regular : ¬TwoLineRoots.bad M p q) (pinned : ∀x∈M,occupied E o (colour x) x)
    (flag : Bool) (e : Direction) (he : e∈FirstDirections.heavy (R n)) (tag : Bool)
    (free : ∀x∈M,e≠d ∨ tag≠colour x) (u : Site) (pos : occupied E o tag u) (through : aligned e (root flag p q) u=true) : u∉M := by
  intro hu;exact (free u hu).elim (fun ne=>ne (((common_layout d hd p q M along on regular).2 flag e he u hu).mp through))
    (fun ne=>ne (one_tag E o pos (pinned u hu)))

/-- The analogous conclusion for the two compulsory reflections permits the
opposite label on the forced line; its diagonal is impossible in the true law. -/
theorem reflected_free_avoids {c n} (E : Construction c n) (o : E.population.Ω) (d : Direction) (hd : d∈FirstDirections.heavy (R n))
    (a : Axis) (x y : Chord) (hx : x∈reflectedPairs (grid n) (aligned d) a) (hy : y∈reflectedPairs (grid n) (aligned d) a)
    (regular : ¬Exceptional (FirstDirections.heavy (R n)) x y) (colour : Bool→Bool) (pinned : ∀j,occupied E o (colour j) (root j x.2 y.2))
    (i : Bool) (e : Direction) (he : e∈FirstDirections.heavy (R n)) (tag : Bool) (free : e≠d ∨ tag≠colour i)
    (u : Site) (pos : occupied E o tag u) (through : aligned e (root i x.1 y.1) u=true) :
    ∀j,u≠root j x.2 y.2 := by
  intro j eq;subst u
  obtain ⟨rfl,edir⟩:=((reflected_layout d hd a x y hx hy regular).2 i j e he).mp through
  exact free.elim (fun ne=>ne edir) (fun ne=>ne (one_tag E o pos (pinned i)))

end
end NoFourCircle.ThirdLayer.RootSlots
