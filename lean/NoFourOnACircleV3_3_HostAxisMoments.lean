import NoFourOnACircleV3_3_HostCutoff
import NoFourOnACircleV3_2_SquareCutoff

/-! # Exact host-axis second moment and its finite leading cutoff -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstSource FirstDirections FirstLineGraph PaperScale SecondGeometry SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

theorem axis_load_eq (m : Model) (a : Axis) (S T : List ThirdLayer.Site)
    (nd : m.grid.Nodup) (old : ∀v∈S++T,v∈m.grid.toFinset) :
    axisLoad m.heavy S T m.grid (m.raw S T) a =
      ∑e∈reflectedPairs (m.grid.toFinset) m.heavy a,summand m a S T e := by
  classical
  let A := reflectedPairs (m.grid.toFinset) m.heavy a
  let f (p : ThirdLayer.Site) := if requiresAxis m.heavy (S++T) p a then m.actual S T p else 0
  change (m.grid.map f).sum = A.sum (fun e=>f e.1)
  rw [←List.sum_toFinset _ nd]
  have sub : A.image Prod.fst ⊆ m.grid.toFinset := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact ((mem_pairs _ _ _ _).mp he).1
  have zeros (p) (hp : p∈m.grid.toFinset) (outside : p∉A.image Prod.fst) : f p=0 := by
    apply if_neg
    rintro ⟨q,hq,ne,heavy,ax⟩
    exact outside (Finset.mem_image.mpr ⟨(p,q),(mem_pairs _ _ _ _).mpr ⟨hp,old _ hq,ne.symm,heavy,ax⟩,rfl⟩)
  rw [←Finset.sum_subset sub zeros]
  apply Finset.sum_image
  intro e he f hf eq
  apply Prod.ext eq
  apply ProbeGraph.opposite_unique
  have ax := ((mem_pairs _ _ _ _).mp he).2.2.2.2.trans
    ((mem_pairs _ _ _ _).mp hf).2.2.2.2.symm
  simpa only [eq] using ax

/-- Expand the true second moment. Shared vacancies and other dependence
remain inside the expectation defining each pair's summand. -/
theorem second_moment_eq {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List ThirdLayer.Site)
    (m : Model) (a : Axis) (n : ℕ) (nd : m.grid.Nodup)
    (old : ∀o∈O,∀v∈S o++T o,v∈m.grid.toFinset) :
    (∑o∈O, μ o*(axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(n:ℚ))^2) =
      (∑e∈reflectedPairs (m.grid.toFinset) m.heavy a,∑f∈reflectedPairs (m.grid.toFinset) m.heavy a,
        meanPair O μ S T m a e f)/(n:ℚ)^2 := by
  let A := reflectedPairs (m.grid.toFinset) m.heavy a
  have swap : (∑e∈A,∑f∈A,meanPair O μ S T m a e f)=∑o∈O, μ o*
      ((∑e∈A,summand m a (S o) (T o) e)^2) := by
    unfold meanPair
    calc
      _ = ∑e∈A,∑o∈O,∑f∈A,μ o*(summand m a (S o) (T o) e*summand m a (S o) (T o) f) := by
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro o _
        simp only [sq,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
  rw [swap, div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [axis_load_eq m a _ _ nd (old _ ho),div_pow,div_eq_mul_inv,mul_assoc]


private theorem double_abs {ι : Type*} (A : Finset ι) (F G err : ι→ι→ℝ)
    (h : ∀e∈A,∀f∈A,|F e f-G e f|≤err e f) :
    |(∑e∈A,∑f∈A,F e f)-(∑e∈A,∑f∈A,G e f)|≤∑e∈A,∑f∈A,err e f := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h e he))


theorem host_axis_cutoff {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (a : Axis) (b : Direction)
    (k : ℕ) (rank : 68+3*k≤R n) :
    let m := (modelData E).model
    let A:=reflectedPairs m.grid.toFinset m.heavy a
    let L:=leading n host E.α E.β E.H
    let P:=SquareReference.cutoffPair m n b k
    let T:=SquareReference.nextPair m n b k
    let M:=∑j∈(atoms E),E.population.mass j*(axisLoad m.heavy ((first E) j) ((second E) j) m.grid (m.raw ((first E) j) ((second E) j)) a/(n:ℚ))^2
    |(M:ℝ)-(∑e∈A,∑f∈A,(predicted (P e f) L:ℝ))/(n:ℝ)^2|≤
      (∑e∈A,∑f∈A,((predicted (T e f) L:ℝ)+
        envelope n E.H (68+3*k)*((cost (P e f) n:ℝ)+(cost (T e f) n:ℝ))))/(n:ℝ)^2 := by
  intro m A L P T M
  let F (e f : Chord) := (meanPair (atoms E) E.population.mass (first E) (second E) m a e f:ℝ)
  let G (e f : Chord) := (predicted (P e f) L:ℝ)
  let err (e f : Chord) := (predicted (T e f) L:ℝ)+envelope n E.H (68+3*k)*((cost (P e f) n:ℝ)+(cost (T e f) n:ℝ))
  have actual : (M:ℝ)=(∑e∈A,∑f∈A,F e f)/(n:ℝ)^2 := by
    have old (j : E.population.Ω) (_ : j∈(atoms E)) (x : ThirdLayer.Site) (hx : x∈(first E) j++(second E) j) : x∈m.grid.toFinset := by
      apply List.mem_toFinset.mpr
      exact (List.mem_append.mp hx).elim (first_in_host E j x) (second_in_host E j x)
    have eq:=second_moment_eq (atoms E) E.population.mass (first E) (second E) m a n (HostThird.sites_nodup (modelData E)) old
    have z:=congrArg (fun x : ℚ=>(x:ℝ)) eq
    change (M:ℝ)=((_/((n:ℚ)^2):ℚ):ℝ) at z
    simpa only [F,A,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_sum] using z
  have bound (e) (he : e∈A) (f) (hf : f∈A) : |F e f-G e f|≤err e f := by
    have included {g : Chord} (hg : g ∈ A) : g ∈ reflectedPairs (grid n) m.heavy a := by
      obtain ⟨x,y,rest⟩ := (mem_pairs _ _ _ _).mp hg
      apply (mem_pairs _ _ _ _).mpr
      exact ⟨loc_in_grid (point g.1) ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp x)).1,
        loc_in_grid (point g.2) ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp y)).1,rest⟩
    have src := leading_pair_truncation E law m rfl a e f (included he) (included hf) b b k rank
    change ((|_ - _|:ℚ):ℝ)≤_ at src
    simpa only [Rat.cast_abs,Rat.cast_sub] using src
  rw [actual]
  change |(∑e∈A,∑f∈A,F e f)/(n:ℝ)^2-(∑e∈A,∑f∈A,G e f)/(n:ℝ)^2|≤(∑e∈A,∑f∈A,err e f)/(n:ℝ)^2
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (double_abs A F G err bound) (sq_nonneg _)

end
end NoFourCircle.HostTransfer
