import NoFourOnACircleV3_3_ConcentrationSharpRates

namespace NoFourCircle.UnorderedOverlap
open Finset DeletionConcentration ActualDeletion TwoColourPopulation PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

/-- A finite list counts each pair at positions i<j exactly once. -/
def later {α : Type} (rel : α→α→Prop) (a : α) (xs : List α) : ℕ :=
  (xs.filter (fun b=>decide (rel a b))).length

def pairs {α : Type} (rel : α→α→Prop) : List α→ℕ
  | []=>0
  | a::xs=>later rel a xs+pairs rel xs

def matrix {α : Type} (rel : α→α→Prop) (xs ys : List α) : ℕ :=
  (xs.map (fun a=>later rel a ys)).sum

private theorem matrix_cons_right {α : Type} (rel : α→α→Prop)
    (symm : ∀a b,rel a b↔rel b a) (a : α) (xs ys : List α) :
    matrix rel xs (a::ys)=later rel a xs+matrix rel xs ys := by
  induction xs with
  | nil=>simp [matrix,later]
  | cons b xs ih=>
    by_cases ab : rel a b
    · have ba := (symm a b).mp ab
      simp [matrix,later,ab,ba] at ih ⊢
      omega
    · have ba : ¬rel b a := fun h=>ab ((symm a b).mpr h)
      simp [matrix,later,ab,ba] at ih ⊢
      omega

private theorem matrix_double {α : Type} (rel : α→α→Prop)
    (symm : ∀a b,rel a b↔rel b a) (irr : ∀a,¬rel a a) (xs : List α) :
    matrix rel xs xs=2*pairs rel xs := by
  induction xs with
  | nil=>simp [matrix,pairs]
  | cons a xs ih=>
    change later rel a (a::xs)+matrix rel xs (a::xs)=_
    have head : later rel a (a::xs)=later rel a xs := by simp [later,irr a]
    rw [head,matrix_cons_right rel symm,ih]
    change later rel a xs+(later rel a xs+2*pairs rel xs)=2*(later rel a xs+pairs rel xs)
    omega

def meet (A B : Finset GridPoint) : Prop := A≠B ∧ ¬Disjoint A B

private theorem meet_symm (A B : Finset GridPoint) : meet A B↔meet B A := by
  simp only [meet,ne_comm,disjoint_comm]

private theorem list_sum (xs : List (Finset GridPoint)) (nd : xs.Nodup)
    (f : Finset GridPoint→ℕ) : ∑A∈xs.toFinset,f A=(xs.map f).sum := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    rw [List.nodup_cons] at nd
    have notmem : a∉xs.toFinset := by simpa using nd.1
    rw [List.toFinset_cons,Finset.sum_insert notmem,List.map_cons,List.sum_cons,ih nd.2]

private theorem filter_card (xs : List (Finset GridPoint)) (nd : xs.Nodup) (A : Finset GridPoint) :
    (xs.toFinset.filter (meet A)).card=later meet A xs := by
  have eq : xs.toFinset.filter (meet A)=(xs.filter (fun B=>decide (meet A B))).toFinset := by
    ext B
    simp
  rw [eq,List.toFinset_card_of_nodup (nd.filter _)]
  rfl

private theorem overlap_card_sum (Q : Finset (Finset GridPoint)) :
    (overlaps Q).card=∑A∈Q,(Q.filter (meet A)).card := by
  rw [←Finset.card_sigma]
  apply Finset.card_bij (fun ab _=>⟨ab.1,ab.2⟩)
  · intro ab hab
    simpa only [overlaps,Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,meet,and_assoc]
      using hab
  · intro a _ b _ eq
    cases a;cases b
    cases eq
    rfl
  · rintro ⟨a,b⟩ h
    refine ⟨(a,b),?_,rfl⟩
    simpa only [overlaps,Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,meet,and_assoc]
      using h

private theorem core_overlap_iff (xs ys : List GridPoint) :
    Deletion.overlaps xs ys=true ↔ ∃p,p∈xs ∧ p∈ys := by
  induction xs with
  | nil=>simp [Deletion.overlaps]
  | cons a xs ih=>
    simp only [Deletion.overlaps,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    aesop

private theorem core_overlap (A B : Finset GridPoint) :
    Deletion.overlaps A.toList B.toList=decide (¬Disjoint A B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [core_overlap_iff,decide_eq_true_eq,Finset.mem_toList]
  exact Finset.not_disjoint_iff.symm

private theorem later_core (A : Finset GridPoint) (xs : List (Finset GridPoint)) (notin : A∉xs) :
    Deletion.laterOverlaps A.toList (xs.map Finset.toList)=later meet A xs := by
  induction xs with
  | nil=>simp [Deletion.laterOverlaps,later]
  | cons B xs ih=>
    have ne : A≠B := by intro eq;apply notin; simp [eq]
    have tail : A∉xs := fun h=>notin (List.mem_cons_of_mem B h)
    rw [List.map_cons,Deletion.laterOverlaps,core_overlap,ih tail]
    simp only [later,List.filter_cons,meet]
    split <;> simp_all [Nat.add_comm]

private theorem pairs_core (xs : List (Finset GridPoint)) (nd : xs.Nodup) :
    Deletion.intersectingPairs (xs.map Finset.toList)=pairs meet xs := by
  induction xs with
  | nil=>simp [Deletion.intersectingPairs,pairs]
  | cons A xs ih=>
    have h := List.nodup_cons.mp nd
    rw [List.map_cons,Deletion.intersectingPairs,later_core A xs h.1,ih h.2]
    rfl

/-- Literal unordered intersecting pairs in the finite family: list order is
used only to select i<j, never to change the geometric overlap predicate. -/
def familyPairs (Q : Finset (Finset GridPoint)) : ℕ :=
  Deletion.intersectingPairs (Q.toList.map Finset.toList)

theorem twice_familyPairs (Q : Finset (Finset GridPoint)) :
    2*familyPairs Q=(overlaps Q).card := by
  have matrixeq := matrix_double meet meet_symm (fun A h=>h.1 rfl) Q.toList
  have cards : (overlaps Q).card=matrix meet Q.toList Q.toList := by
    rw [overlap_card_sum]
    have eq : ∑A∈Q,(Q.filter (meet A)).card=
        ∑A∈Q,later meet A Q.toList := by
      apply Finset.sum_congr rfl
      intro A _
      simpa using filter_card Q.toList Q.nodup_toList A
    rw [eq]
    simpa only [Finset.toList_toFinset,matrix] using list_sum Q.toList Q.nodup_toList (fun A=>later meet A Q.toList)
  rw [familyPairs,pairs_core Q.toList Q.nodup_toList,←matrixeq,cards]

/-- The actual unordered statistic on each sample outcome. -/
def actualCount (both : Bool) (Q : Finset (Finset GridPoint))
    (o : List GridPoint×List GridPoint) : ℚ :=
  (familyPairs (presentFamily Q (selected both o)):ℚ)

theorem twice_actualCount (both : Bool) (Q : Finset (Finset GridPoint))
    (o : List GridPoint×List GridPoint) :
    2*actualCount both Q o=overlapCount both Q o := by
  rw [actualCount,ActualDeletion.overlaps_eq_card]
  exact_mod_cast twice_familyPairs (presentFamily Q (selected both o))

theorem twice_expectation {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) :
    2*E.population.average (actualCount both Q)=E.population.average (overlapCount both Q) := by
  rw [←average_scale]
  apply congrArg E.population.average
  funext o
  exact twice_actualCount both Q o

/-- The paper's stronger sandwich uses its unordered Y, on the actual sample. -/
theorem actual_unordered_deletion_sandwich {c n} (E : Construction c n) (both : Bool)
    (i : E.population.Ω) :
    count both (CollinearPairs.family n (R n)) (E.population.outcome i)-
      actualCount both (CollinearPairs.family n (R n)) (E.population.outcome i) ≤
        (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList:ℚ) ∧
    (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList:ℚ)≤
      count both (CollinearPairs.family n (R n)) (E.population.outcome i) := by
  constructor
  · let S := selected both (E.population.outcome i)
    let Q := presentFamily (CollinearPairs.family n (R n)) S
    obtain ⟨hits,hh,len⟩ := PackingLaw.deletion_attained S.toList
    have hitting : Deletion.HitsAll (Q.toList.map Finset.toList) hits := by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
      have sub' : A⊆S.toList.toFinset := by simpa using sub
      obtain ⟨C,hC,eq⟩ := block_representation S.toList S.nodup_toList A sub'
        (CollinearPairs.family_four mem) (family_line mem)
      obtain ⟨p,hp,hit⟩ := hh C hC
      refine ⟨p,?_,hit⟩
      rw [←eq]
      simpa using hp
    have lower := Deletion.hitting_lower (Q.toList.map Finset.toList) hits hitting
    have natural : Q.card≤PackingLaw.deletionNumber S.toList+familyPairs Q := by
      have lenQ : (Q.toList.map Finset.toList).length=Q.card := by simp
      change (Q.toList.map Finset.toList).length-familyPairs Q≤hits.length at lower
      rw [lenQ] at lower
      omega
    rw [count_eq_card]
    change (Q.card:ℚ)-(familyPairs Q:ℚ)≤(PackingLaw.deletionNumber S.toList:ℚ)
    have cast : (Q.card:ℚ)≤PackingLaw.deletionNumber S.toList+familyPairs Q := by exact_mod_cast natural
    linarith only [cast]
  · exact (actual_deletion_sandwich E both i).2

theorem actualCount_nonneg (both : Bool) (Q : Finset (Finset GridPoint))
    (o : List GridPoint×List GridPoint) : 0≤actualCount both Q o := by
  unfold actualCount
  positivity

theorem expectation_nonneg {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) : 0≤E.population.average (actualCount both Q) := by
  unfold Population.average
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (E.population.nonneg i) (actualCount_nonneg _ _ _))

theorem eventually_actual_unordered_rate {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀E : Construction c n,PatternLaw E → ThirdLayer.SquareReference.MomentPaperWindow E →
    ∀both : Bool,(E.population.average (actualCount both (lightFamily n (R n))):ℝ)≤
      11962369*(n:ℝ)/(R n:ℝ)^2 := by
  filter_upwards [eventually_actual_overlap_rate cp] with n bound
  intro E law w both
  have twice := twice_expectation E both (lightFamily n (R n))
  have cast := congrArg (fun x : ℚ=>(x:ℝ)) twice
  push_cast at cast
  have nn : (0:ℝ)≤(E.population.average (actualCount both (lightFamily n (R n))):ℝ) :=
    Rat.cast_nonneg.mpr (expectation_nonneg E both _)
  have upper := bound E law w both
  linarith only [cast,nn,upper]

end
end NoFourCircle.UnorderedOverlap

namespace NoFourCircle.SectionSeven
open Filter PaperScale DeletionConcentration TwoColourPopulation UnorderedOverlap
noncomputable section

def SampleSequence.expectedUnorderedOverlap (s : SampleSequence) (both : Bool) (n : ℕ) : ℝ :=
  if hn : s.start≤n then
    ((s.sample n hn).construction.population.average (actualCount both (lightFamily n (R n))):ℝ)
  else 0

theorem SampleSequence.unordered_overlap_isBigO (s : SampleSequence) (both : Bool) :
    s.expectedUnorderedOverlap both =O[atTop] (fun n : ℕ=>(n:ℝ)/(R n:ℝ)^2) := by
  apply Asymptotics.IsBigO.of_bound 11962369
  filter_upwards [eventually_actual_unordered_rate s.positive,eventually_ge_atTop s.start]
    with n bound hn
  rw [SampleSequence.expectedUnorderedOverlap,dif_pos hn]
  have nn : (0:ℝ)≤((s.sample n hn).construction.population.average
      (actualCount both (lightFamily n (R n))):ℝ) :=
    Rat.cast_nonneg.mpr (expectation_nonneg _ _ _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn,
    abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)/(R n:ℝ)^2)]
  simpa only [mul_div_assoc] using bound (s.sample n hn).construction
    (s.sample n hn).pattern (s.sample n hn).window both

end
end NoFourCircle.SectionSeven
