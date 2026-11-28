import NoFourOnACircleV3_2_Matching

/-! # The first matching as the finite probability law of Section 3 -/
namespace NoFourCircle.SourceMatching
open RootTestVariance
noncomputable section
open scoped BigOperators

theorem sum_positions {A : Type} (xs : List A) (f : A→ℚ) :
    (∑i : Fin xs.length, f (xs.get i))=(xs.map f).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]

/-- Exact sum over the atom indices, including repeated outputs. -/
theorem joint_sum (G : FiniteTypedHypergraph) (l : G.MatchingLaw) (es : List G.Edge) :
    G.inclusionProbability l es=(l.atoms.map (fun z=>z.2*occurs es z.1)).sum := by
  unfold FiniteTypedHypergraph.inclusionProbability
  generalize l.atoms=xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    change (if G.includes es a.1 then a.2 else 0)+_ = a.2*occurs es a.1+(xs.map _).sum
    rw [ih]
    change (if G.includes es a.1 then a.2 else 0)+_ = a.2*(if G.includes es a.1 then 1 else 0)+_
    cases G.includes es a.1 <;> simp

section Pushforward
variable {Ω A : Type} [Fintype Ω] [DecidableEq A]
private def support (f : Ω→List A) := Finset.univ.image f
private def mass (f : Ω→List A) (w : Ω→ℚ) (y : List A) :=
  ∑i, if f i=y then w i else 0

private theorem push_expect (f : Ω→List A) (w : Ω→ℚ) (g : List A→ℚ) :
    sumF (support f).toList (fun y=>mass f w y*g y) = ∑i,w i*g (f i) := by
  classical
  unfold sumF
  rw [←List.sum_toFinset _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset]
  unfold mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have inc : f i∈support f := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,inc,if_true]

/-- Coalesce identical matching lists, preserving their total probability. -/
def imageLaw (f : Ω→List A) (w : Ω→ℚ) (nonneg : ∀i,0≤w i) (norm : ∑i,w i=1) : FiniteLaw A where
  outcomes := (support f).toList
  mass := mass f w
  nonnegative := by
    intro y _
    apply Finset.sum_nonneg
    intro i _
    split <;> simp_all
  normalized := by simpa using (push_expect f w (fun _=>1)).trans (by simpa using norm)

theorem image_mean (f : Ω→List A) (w : Ω→ℚ) (nn : ∀i,0≤w i) (norm : ∑i,w i=1) (g : List A→ℚ) :
    mean (imageLaw f w nn norm) g=∑i,w i*g (f i) := push_expect f w g

theorem image_support (f : Ω→List A) (w : Ω→ℚ) (nn : ∀i,0≤w i) (norm : ∑i,w i=1)
    (y : List A) (mem : y∈(imageLaw f w nn norm).outcomes) : ∃i, f i=y := by
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp (Finset.mem_toList.mp mem)
  exact ⟨i,same⟩

end Pushforward

def actualLaw (G : FiniteTypedHypergraph) (l : G.MatchingLaw) : FiniteLaw G.Edge :=
  let f := fun i : Fin l.atoms.length=>(l.atoms.get i).1
  let w := fun i : Fin l.atoms.length=>(l.atoms.get i).2
  imageLaw f w (fun i=>l.nonnegative _ (List.get_mem _ i))
    ((sum_positions l.atoms Prod.snd).trans l.totalMass)

theorem inclusion_eq (G : FiniteTypedHypergraph) (l : G.MatchingLaw) (es : List G.Edge) :
    inclusion (actualLaw G l) es=G.inclusionProbability l es := by
  rw [joint_sum,←sum_positions]
  exact push_expect (fun i : Fin l.atoms.length=>(l.atoms.get i).1)
    (fun i=>(l.atoms.get i).2) (occurs es)

/-- Every supported first-layer outcome is an actual matching, including
when many distinct Bernoulli histories lead to the same subset. -/
theorem support_matching (G : FiniteTypedHypergraph) (l : G.MatchingLaw)
    (o : List G.Edge) (h : o∈(actualLaw G l).outcomes) : G.IsMatching o := by
  change o∈(support _).toList at h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
  exact l.matching _ (List.get_mem ..)

def ok (G : FiniteTypedHypergraph) (es : List G.Edge) : Bool := by
  classical
  exact decide (G.IsMatching es)

theorem matching_source {G : FiniteTypedHypergraph} (l : G.MatchingLaw) (μ ε : ℚ) (cut : ℕ)
    (u : G.UniformMatchingLaw l μ ε cut) : SourceLaw (actualLaw G l) (ok G) μ ε cut := by
  classical
  intro es nd len
  rw [inclusion_eq]
  by_cases m : G.IsMatching es
  · have yes : ok G es=true := by simpa only [ok,decide_eq_true_eq] using m
    rw [yes,if_pos rfl]
    exact u.2.2 es m len
  · have no : ok G es=false := by simpa only [ok,decide_eq_false_iff_not] using m
    simp only [no,Bool.false_eq_true,if_false]
    obtain ⟨e,he,f,hf,ne,bad⟩ : ∃e∈es,∃f∈es,e≠f ∧ ¬G.EdgeDisjoint e f := by
      by_contra! h
      exact m ⟨nd,fun e he f hf ne=>h e he f hf ne⟩
    exact G.incompatible_inclusion_zero l es he hf ne bad

end
end NoFourCircle.SourceMatching
