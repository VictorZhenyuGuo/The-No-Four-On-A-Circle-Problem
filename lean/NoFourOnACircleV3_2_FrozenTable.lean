import NoFourOnACircleV3_2_Construction
import NoFourOnACircleV3_2_LineRecord
import NoFourOnACircleV3_2_FrozenKernel

namespace NoFourCircle.FrozenLine
open RootTestGeometry RootTestVariance JointPattern.Grid FirstSource TwoColourPopulation PaperScale
open LineRecordTransfer PaperPattern RowConditional FirstDirections RegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

private def pick (L : Finset GridPoint) (S : List GridPoint) : Option L :=
  if h : ∃x : L,x.val∈S then some h.choose else none

private theorem pick_eq (L : Finset GridPoint) (S : List GridPoint) (u : L)
    (uniq : ∀x y : L,x.val∈S→y.val∈S→x=y) : pick L S=some u ↔u.val∈S := by
  unfold pick
  split_ifs with h
  · simp only [Option.some.injEq];constructor
    · rintro rfl;exact h.choose_spec
    · exact uniq _ _ h.choose_spec
  · simp only [false_iff];exact fun mem=>h ⟨u,mem⟩

private theorem uniq {n : ℕ} {r : ℕ} (d p : GridPoint) (hd : d∈dirs r) (S : List GridPoint)
    (ok : compatible n (dirs r).toFinset S.toFinset) :
    ∀x y : line n d p,x.val∈S → y.val∈S → x=y := by
  intro x y hx hy;apply Subtype.ext;by_contra ne
  have px : parallel d p x.val:=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp x.property)).2
  have py : parallel d p y.val:=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp y.property)).2
  apply ok.2 x.val (List.mem_toFinset.mpr hx) y.val (List.mem_toFinset.mpr hy) ne
  refine ⟨ok.1 (List.mem_toFinset.mpr hx),d,List.mem_toFinset.mpr hd,?_⟩
  unfold parallel at *;linarith only [px,py]

def observed {c n} (E : Construction c n) (d p : GridPoint) (i : E.population.Ω) : Option (line n d p) × Option (line n d p) :=
  (pick (line n d p) (E.population.outcome i).1,pick (line n d p) (E.population.outcome i).2)

theorem observed_hits {c n} (E : Construction c n) (d p : GridPoint) (hd : d∈dirs (R n)) (i : E.population.Ω) (u : line n d p) :
    ((observed E d p i).1=some u ↔u.val∈(E.population.outcome i).1) ∧
    ((observed E d p i).2=some u ↔u.val∈(E.population.outcome i).2) := by
  have h:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support i
  exact ⟨pick_eq _ _ _ (uniq d p hd _ h.2.1),pick_eq _ _ _ (uniq d p hd _ h.2.2.1)⟩

def recordTable {c n} (E : Construction c n) (d p : GridPoint) :=
  let L:=line n d p
  table Finset.univ E.population.mass (fun i=>pick L (E.population.outcome i).1) (fun i=>pick L (E.population.outcome i).2)

theorem table_total {c n} (E : Construction c n) (d p : GridPoint) :
    ∑i,∑j,recordTable E d p i j=1 :=
  table_normalized _ _ _ _ E.population.total

/-- Actual complete-record table marginals and its two-point entries are
exactly the cylinders of the single finite population of Section 3. -/
theorem table_cylinders {c n} (E : Construction c n) (d p : GridPoint) (hd : d∈dirs (R n)) :
    (∀x : line n d p,∑j,recordTable E d p (some x) j=E.prob [x.val] []) ∧
    (∀y : line n d p,∑i,recordTable E d p i (some y)=E.prob [] [y.val]) ∧
    (∀x y : line n d p,recordTable E d p (some x) (some y)=E.prob [x.val] [y.val]) := by
  have ok i:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support i
  have f (i) (x : line n d p) : pick (line n d p) (E.population.outcome i).1=some x ↔ x.val∈(E.population.outcome i).1 :=
    pick_eq _ _ _ (uniq d p hd _ (ok i).2.1)
  have g (i) (x : line n d p) : pick (line n d p) (E.population.outcome i).2=some x ↔ x.val∈(E.population.outcome i).2 :=
    pick_eq _ _ _ (uniq d p hd _ (ok i).2.2.1)
  constructor
  · intro x;unfold recordTable table Construction.prob Population.average
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    by_cases hit : x.val∈(E.population.outcome i).1
    · simp [(f i x).mpr hit,occurs,hit]
    · simp [show pick (line n d p) (E.population.outcome i).1≠some x from fun e=>hit ((f i x).mp e),occurs,hit]
  constructor
  · intro y;unfold recordTable table Construction.prob Population.average
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    by_cases hit : y.val∈(E.population.outcome i).2
    · simp [(g i y).mpr hit,occurs,hit]
    · simp [show pick (line n d p) (E.population.outcome i).2≠some y from fun e=>hit ((g i y).mp e),occurs,hit]
  · intro x y;unfold recordTable table Construction.prob Population.average
    apply Finset.sum_congr rfl;intro i _
    simp only [f,g,occurs,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq]
    split_ifs <;> simp_all

end
end NoFourCircle.FrozenLine
