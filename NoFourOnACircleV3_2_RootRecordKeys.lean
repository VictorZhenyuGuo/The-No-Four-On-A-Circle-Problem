import NoFourOnACircleV3_2_RootLineSlots

/-! # The common record is a single random record in the two physical root weights -/
namespace NoFourCircle.ThirdLayer.RootSlots
open FirstDirections RootTestGeometry FirstSource TwoColourPopulation PaperScale TwoAxisRoots AxisVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev TaggedLine := Direction × ℤ × Bool

def lookup (S T : List Site) (k : TaggedLine) : Option Site :=
  (if k.2.2 then T else S).find? (fun q=>decide (k.1.1*q.2-k.1.2*q.1=k.2.1))

theorem lookup_eq (S T : List Site) (p : Site) (d : Direction) (tag : Bool) :
    lookup S T (key p d tag)=(if tag then T else S).find? (aligned d p) := by
  have eq : (fun q : Site=>decide (d.1*q.2-d.2*q.1=d.1*p.2-d.2*p.1))=aligned d p := by
    funext q;apply Bool.eq_iff_iff.mpr
    simp only [aligned,decide_eq_true_eq];constructor <;> intro h <;> linarith only [h]
  unfold lookup;dsimp only [key]
  rw [eq]

/-- Both roots read their data from this same keyed table on every history. -/
theorem actual_record (S T : List Site) (p : Site) (d : Direction) :
    actualRecord d p S T = match lookup S T (key p d false),lookup S T (key p d true) with
      | none,none => .empty
      | some u,none => .first u
      | none,some v => .second v
      | some u,some v => .both u v := by rw [lookup_eq,lookup_eq];rfl

def keys (r : ℕ) (p : Site) := ((FirstDirections.heavy r) ×ˢ (Finset.univ : Finset Bool)).image (fun k=>key p k.1 k.2)

theorem key_count (r : ℕ) (p : Site) : (keys r p).card=2*(FirstDirections.heavy r).card := by
  rw [keys,Finset.card_image_of_injective]
  · simp [mul_comm]
  · intro a b h;obtain ⟨d,t,g⟩:=(key_eq ..).mp h;exact Prod.ext d t

private theorem has {r p d t} (hd : d∈FirstDirections.heavy r) : key p d t∈keys r p :=
  Finset.mem_image.mpr ⟨(d,t),Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩,rfl⟩

theorem common_keys {r} (d : Direction) (hd : d∈FirstDirections.heavy r) (p q : Site) (M : Finset Site)
    (along : aligned d p q=true) (on : ∀x∈M,aligned d p x=true) (keep : ¬TwoLineRoots.bad M p q) :
    keys r p∩keys r q={key p d false,key p d true} := by
  have layout:=(common_layout d hd p q M along on keep).1
  ext k;constructor
  · intro h;obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp h).1
    obtain ⟨f,hf,eq⟩:=Finset.mem_image.mp (Finset.mem_inter.mp h).2
    obtain ⟨a,b,t⟩:=(layout e.1 (Finset.mem_product.mp he).1 f.1 (Finset.mem_product.mp hf).1 e.2 f.2).mp eq.symm
    rw [a];cases e.2 <;> simp
  · intro h;have both (tag : Bool) : key p d tag∈keys r p∩keys r q := by
      have eq : key p d tag=key q d tag:=(key_eq _ _ _ _ _ _).mpr ⟨rfl,rfl,along⟩
      exact Finset.mem_inter.mpr ⟨has hd,eq ▸has hd⟩
    rcases Finset.mem_insert.mp h with h|h
    · exact h ▸both false
    · exact (Finset.mem_singleton.mp h) ▸both true

theorem axis_keys {r n} (d : Direction) (hd : d∈FirstDirections.heavy r) (a : Axis) (x y : Chord)
    (hx : x∈reflectedPairs (grid n) (aligned d) a) (hy : y∈reflectedPairs (grid n) (aligned d) a)
    (keep : ¬Exceptional (FirstDirections.heavy r) x y) : Disjoint (keys r x.1) (keys r y.1) := by
  apply Finset.disjoint_left.mpr;intro k hk hyk
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨f,_,eq⟩:=Finset.mem_image.mp hyk
  exact (reflected_layout d hd a x y hx hy keep).1 e.1 (Finset.mem_product.mp he).1 f.1 e.2 f.2 eq.symm

/-- The rank-normalized weight read from one line-record table. -/
def readRecord (state : TaggedLine→Option Site) (d : Direction) (p : Site) : LineRecords.Record Site :=
  match state (key p d false),state (key p d true) with
  | none,none => .empty
  | some u,none => .first u
  | none,some v => .second v
  | some u,some v => .both u v

def rawFrom (m : Model) (state : TaggedLine→Option Site) (p : Site) :=
  Nibble.product (m.dirs.map (fun d=>m.response d p (readRecord state d p) false none))/(2*m.G p)

def jointTable (r : ℕ) (p q : Site) (S T : List Site) (k : TaggedLine) : Option Site :=
  if k∈keys r p∪keys r q then lookup S T k else none

/-- This is the product of the two actual Section 5 weights including their
original global gates. The record table fed to both weights is shared and
is indexed by the union of distinct tagged supporting lines. -/
theorem merged_actual_weights (r : ℕ) (m : Model) (dirs : ∀d∈m.dirs,d∈FirstDirections.heavy r)
    (p q : Site) (S T : List Site) :
    m.actual S T p*m.actual S T q =
      weight m.heavy S T (rawFrom m (jointTable r p q S T)) p * weight m.heavy S T (rawFrom m (jointTable r p q S T)) q := by
  have raw (x : Site) (keep : keys r x⊆keys r p∪keys r q) : m.raw S T x=rawFrom m (jointTable r p q S T) x := by
    unfold Model.raw rawFrom
    congr 2;apply List.map_congr_left;intro d hd
    have one (b : Bool) : jointTable r p q S T (key x d b)=lookup S T (key x d b):=if_pos (keep (has (dirs d hd)))
    rw [actual_record,readRecord,one,one]
  have xeq (x : Site) (keep : keys r x⊆keys r p∪keys r q) : m.actual S T x=weight m.heavy S T (rawFrom m (jointTable r p q S T)) x := by
    unfold Model.actual weight;rw [raw x keep]
  rw [xeq p Finset.subset_union_left,xeq q Finset.subset_union_right]

end
end NoFourCircle.ThirdLayer.RootSlots
