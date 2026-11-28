import NoFourOnACircleV3_2_RootFactors
/-! # The two-root source budget on the original partner normalization -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder FirstSource FirstLineGraph FirstDirections PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem alternative {n : ℕ} (m : Model) (e : Chord) (b : Direction) (f : Bool) (T : Poly)
    (h : T∈leftFactors m n e b f) :
    T=mon ∅ ∅ (altered f ((2*m.G e.1)⁻¹)) ∨ T=recordPoly {e.1} .empty ∨ T=mon ∅ ∅ 1 ∨
      ∃d∈m.dirs,T=fullLinePoly (grid n) m.heavy d e.1 (fun r=>altered f (m.response d e.1 r false none)) := by
  rcases List.mem_cons.mp h with eq|tail
  · exact Or.inl eq
  rcases List.mem_cons.mp tail with eq|other
  · exact Or.inr (Or.inl eq)
  rcases List.mem_append.mp other with row|unit
  · obtain ⟨d,hd,eq⟩:=List.mem_map.mp row
    exact Or.inr (Or.inr (Or.inr ⟨d,(List.mem_filter.mp hd).1,eq.symm⟩))
  · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp unit)))

theorem factors_degree {n : ℕ} (m : Model) (e : Chord) (b : Direction) (f : Bool) :
    ∀T∈leftFactors m n e b f,bounded T 6 := by
  intro T h
  rcases alternative m e b f T h with rfl|rfl|rfl|⟨d,_,rfl⟩
  · intro t ht;exact (scalar_degree _ t ht).trans (by decide)
  · intro t ht;exact (record_degree _ _ t ht).trans (by decide)
  · intro t ht;exact (scalar_degree _ t ht).trans (by decide)
  · exact full_line_degree _ _ _ _ _

theorem factors_length {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (e : Chord) (b : Direction) (f : Bool) :
    (leftFactors m n e b f).length≤8 := by
  have cap : (m.dirs.filter (keepForced b)).length≤5:=dm ▸ kept_count (R n) b
  simp only [leftFactors,rowFactors,List.length_cons,List.length_append,List.length_map,List.length_nil]
  omega

theorem one_factor_budget {n : ℕ} (np : 0<n) (m : Model) (e : Chord) (b : Direction) (f : Bool) (D : ℚ)
    (d1 : 1≤D) (den : |(2*m.G e.1)⁻¹|≤D) (responses : ∀d∈m.dirs,∀r,|m.response d e.1 r false none|≤D)
    (lengths : ∀d∈m.dirs,((grid n).filter (fun x=>aligned d e.1 x=true)).card≤n)
    (T : Poly) (h : T∈leftFactors m n e b f) (V : Poly) (size : bounded V 100) :
    cost (times T V) n≤10^9*D*cost V n := by
  have d0:=zero_le_one.trans d1
  have cv:=budget_nonneg V n
  have dCap : D≤10^9*D := by linarith only [d0]
  have maybe (x : ℚ) : |altered f x|=|x| := by cases f <;> simp [altered]
  rcases alternative m e b f T h with rfl|rfl|rfl|⟨d,hd,rfl⟩
  · rw [scalar_cash,maybe]
    exact mul_le_mul_of_nonneg_right (den.trans dCap) cv
  · let l : Finset ThirdLayer.Site:={e.1}
    have len : l.card≤n := by simpa [l] using np
    have cap:=all_record_budget n np l len V 100 size
    have member : (none,none)∈choices l := by simp [choices]
    have one:=Finset.single_le_sum (s:=choices l) (f:=fun q=>cost (times (recordPoly l (packRecord q)) V) n)
      (fun q _=>budget_nonneg _ n) member
    change cost (times (recordPoly l .empty) V) n≤_
    apply (one.trans cap).trans
    exact mul_le_mul_of_nonneg_right (by norm_num;linarith only [d1]) cv
  · rw [scalar_cash,abs_one,one_mul]
    exact le_mul_of_one_le_left cv (d1.trans dCap)
  · have est:=full_line_budget n np m.heavy d e.1 (fun r=>altered f (m.response d e.1 r false none)) D
      (fun r=>(maybe _).trans_le (responses d hd r)) (lengths d hd) V 100 size
    apply est.trans
    exact mul_le_mul_of_nonneg_right (by norm_num;linarith only [d0]) cv

/-- The compulsory-site double normalization persists after all ten
retained line records, every associated vacancy, and both root exclusions. -/
theorem pair_base_budget {n : ℕ} (np : 0<n) (m : Model) (dm : m.dirs=inventory (R n)) (e g : Chord)
    (b d : Direction) (f : Bool) (D : ℚ) (d1 : 1≤D)
    (den : ∀p,p=e.1 ∨ p=g.1 → |(2*m.G p)⁻¹|≤D) (responses : ∀p,p=e.1 ∨ p=g.1 → ∀v∈m.dirs,∀r,|m.response v p r false none|≤D)
    (lengths : ∀p,p=e.1 ∨ p=g.1 → ∀v∈m.dirs,((grid n).filter (fun x=>aligned v p x=true)).card≤n) :
    cost (times (selectedRoot m n e b f) (selectedRoot m n g d f)) n≤
      (10^9*D)^16*(if e.2=g.2 then 2/(n:ℚ)+7/(n:ℚ)^2 else (2/(n:ℚ)+1/(n:ℚ)^2)^2) := by
  let L:=leftFactors m n e b f++leftFactors m n g d f
  let B:=times (oldPoly e.2) (oldPoly g.2)
  let C:=10^9*D
  have cap : L.length≤16 := by
    simp only [L,List.length_append]
    have E:=factors_length m dm e b f
    have G:=factors_length m dm g d f
    omega
  have deg (T) (h : T∈L) := (List.mem_append.mp h).elim (factors_degree m e b f T) (factors_degree m g d f T)
  have step (T) (h : T∈L) (V : Poly) (sv : bounded V 100) : cost (times T V) n≤C*cost V n :=
    (List.mem_append.mp h).elim
      (fun x=>one_factor_budget np m e b f D d1 (den _ (Or.inl rfl)) (responses _ (Or.inl rfl)) (lengths _ (Or.inl rfl)) T x V sv)
      (fun x=>one_factor_budget np m g d f D d1 (den _ (Or.inr rfl)) (responses _ (Or.inr rfl)) (lengths _ (Or.inr rfl)) T x V sv)
  have c1 : 1≤C := by dsimp [C];linarith only [d1]
  have est:=chain_budget n L B 4 6 100 (times_degree (old_degree _) (old_degree _)) deg (by omega) C (zero_le_one.trans c1) step
  rw [read_cost (pair_factors m n e g b d f) n,←old_pair_cost]
  exact est.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 cap) (budget_nonneg _ n))

end
end NoFourCircle.ThirdLayer.PopulationTransfer
