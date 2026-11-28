import NoFourOnACircleV3_2_RegularRecords
import NoFourOnACircleV3_2_TwoAxisRoots
import NoFourOnACircleV3_2_TwoLineRoots
import NoFourOnACircleV3_2_ActualSharedProbe

/-! # The geometric line-family identification for two physical roots -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots FrozenLine PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Index (r : ℕ) := SecondGraph.Dir r
abbrev Key (r : ℕ) := Index r×ℤ

def intercept (d : Direction) (p : Site) : ℤ:=d.1*p.2-d.2*p.1

def key {r} (p : Site) (i : Index r) : Key r:=(i,intercept (direction r i) p)

theorem intercept_iff (d : Direction) (x y : Site) : intercept d x=intercept d y ↔ aligned d x y=true := by
  simp only [intercept,aligned,decide_eq_true_eq]
  constructor <;> intro h <;> linarith only [h]

theorem along_unique {r} {p q : Site} (pq : p≠q) {i j : Index r}
    (first : aligned (direction r i) p q=true) (second : aligned (direction r j) p q=true) : i=j := by
  by_contra ne
  have nz:=different r i j ne
  have di : (point (direction r i)).x*(point (direction r j)).y-(point (direction r i)).y*(point (direction r j)).x≠0:=sub_ne_zero.mpr nz
  have e:=line_intersection_unique (p:=point p) (q:=point p) (x:=point p) (y:=point q) di
    (by simp [parallel]) (of_decide_eq_true first) (by simp [parallel]) (of_decide_eq_true second)
  exact pq (point_inj e)

def face {r} (p : Site) (U : Finset (Index r)) : Finset (Key r):=U.image (key p)

def merged {r} (p q : Site) (U V : Finset (Index r)) : Finset (Key r):=face p U∪face q V

theorem member {r} (p : Site) (U : Finset (Index r)) (k : Key r) :
    k∈face p U ↔ k.1∈U ∧ key p k.1=k := by
  constructor
  · intro h;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h;exact ⟨hi,rfl⟩
  · rintro ⟨hi,e⟩;exact Finset.mem_image.mpr ⟨k.1,hi,e⟩

/-- The complete overlap is either the single compulsory line or empty,
for arbitrary subfamilies of directions selected by the cutoff. -/
theorem line_overlap {r} (p q : Site) (pq : p≠q) (b : Index r) (on : aligned (direction r b) p q=true)
    (U V : Finset (Index r)) : face p U∩face q V=if b∈U∧b∈V then {key p b} else ∅ := by
  have eq : key p b=key q b:=Prod.ext rfl ((intercept_iff ..).mpr on)
  have common (k : Key r) (h : k∈face p U∩face q V) : k=key p b ∧ b∈U ∧ b∈V := by
    obtain ⟨old,new⟩:=Finset.mem_inter.mp h
    obtain ⟨u,hp⟩:=(member p U k).mp old
    obtain ⟨v,hq⟩:=(member q V k).mp new
    have same:=along_unique pq ((intercept_iff ..).mp (congrArg Prod.snd (hp.trans hq.symm))) on
    exact ⟨hp.symm.trans (congrArg (key p) same),same ▸u,same ▸v⟩
  by_cases h : b∈U ∧ b∈V
  · rw [if_pos h]
    ext k;constructor
    · intro hk;exact Finset.mem_singleton.mpr (common k hk).1
    · intro hk;obtain rfl:=Finset.mem_singleton.mp hk
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem (key p) h.1,eq.symm ▸Finset.mem_image_of_mem (key q) h.2⟩
  · rw [if_neg h]
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun k hk=>h (common k hk).2)

theorem regular_endpoints {r} {e f : Chord} (regular : ¬Exceptional (inventory r).toFinset e f)
    (a b : Bool) (i : Index r) : ¬aligned (direction r i) (endpoint a e) (endpoint b f)=true :=
  fun along=>regular ⟨a,b,Or.inr ⟨direction r i,List.mem_toFinset.mpr (List.get_mem ..),along⟩⟩

/-- On a retained pair of reflected two-root chords there are no common
line-record keys at all. Only the axis itself is shared. -/
theorem axis_disjoint {r} {e f : Chord} (regular : ¬Exceptional (inventory r).toFinset e f)
    (U V : Finset (Index r)) : Disjoint (face e.1 U) (face f.1 V) := by
  apply Finset.disjoint_left.mpr
  intro k ke kf
  have h:=((member e.1 U k).mp ke).2.trans ((member f.1 V k).mp kf).2.symm
  exact regular_endpoints regular false false k.1 ((intercept_iff ..).mp (congrArg Prod.snd h))

/-- The two obligatory old partners on a common bisector lie only on
their designated line, never on the other root's tested lines. -/
theorem forced_partners {r} {e f : Chord} (regular : ¬Exceptional (inventory r).toFinset e f)
    (ep : e.1≠e.2) (fp : f.1≠f.2) (b : Index r)
    (eb : aligned (direction r b) e.1 e.2=true) (fb : aligned (direction r b) f.1 f.2=true) :
    (∀i,aligned (direction r i) e.1 e.2=true ↔ i=b) ∧
    (∀i,aligned (direction r i) f.1 f.2=true ↔ i=b) ∧
    (∀i,¬aligned (direction r i) e.1 f.2=true) ∧
    (∀i,¬aligned (direction r i) f.1 e.2=true) := by
  refine ⟨fun i=>⟨fun h=>along_unique ep h eb,fun eq=>eq ▸eb⟩,fun i=>⟨fun h=>along_unique fp h fb,fun eq=>eq ▸fb⟩,
    fun i=>regular_endpoints regular false true i,?_⟩
  intro i h
  exact regular_endpoints regular true false i ((intercept_iff ..).mp ((intercept_iff ..).mpr h).symm)

def pivot {r} (p q : Site) (U : Finset (Index r)) (k : Key r) := if k∈face p U then p else q

theorem canonical_key {r} (p q : Site) (U V : Finset (Index r)) (k : Key r) (hk : k∈merged p q U V) :
    key (pivot p q U k) k.1=k := by
  rcases Finset.mem_union.mp hk with h|h
  · rw [pivot,if_pos h]; exact ((member p U k).mp h).2
  · by_cases old : k∈face p U
    · rw [pivot,if_pos old];exact ((member p U k).mp old).2
    · rw [pivot,if_neg old];exact ((member q V k).mp h).2

/-- One dependent demand per geometric line. The two labels of every
selected line take their values in the same actual finite carrier. -/
abbrev Slots {r} (p q : Site) (U V : Finset (Index r)) := {k // k∈merged p q U V}
def carrier {r} (n : ℕ) (p q : Site) (U : Finset (Index r)) (k : Key r) :=
  line n (point (direction r k.1)) (point (pivot p q U k))

def demands {r} (n : ℕ) (p q : Site) (U V : Finset (Index r))
    (pick : (k : Slots p q U V)→Option (carrier n p q U k.val)×Option (carrier n p q U k.val))
    (k : Slots p q U V) : Demand n :=
  ⟨point (direction r k.val.1),point (pivot p q U k.val),(pick k).1,(pick k).2⟩

theorem demands_heavy {r} (n : ℕ) (p q : Site) (U V : Finset (Index r))
    (pick : (k : Slots p q U V)→Option (carrier n p q U k.val)×Option (carrier n p q U k.val))
    (k : Slots p q U V) : (demands n p q U V pick k).d∈dirs r :=
  List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩

/-- The line record is root-independent after its geometric key is
known, including for one-site square intersections. -/
theorem actual_canonical {r} (p q v : Site) (U V : Finset (Index r)) (i : Index r) (hk : key v i∈merged p q U V)
    (S T : List Site) :
    actualRecord (direction r i) (pivot p q U (key v i)) S T=actualRecord (direction r i) v S T := by
  have eq:=congrArg Prod.snd (canonical_key p q U V _ hk)
  have pred : aligned (direction r i) (pivot p q U (key v i))=aligned (direction r i) v := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [←intercept_iff,←intercept_iff]
    change intercept (direction r i) (pivot p q U (key v i))=intercept (direction r i) v at eq
    rw [eq]
  unfold actualRecord
  rw [pred]

end
end NoFourCircle.ThirdLayer.MergedRootLines
