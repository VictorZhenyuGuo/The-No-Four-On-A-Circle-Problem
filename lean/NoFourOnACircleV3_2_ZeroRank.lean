import NoFourOnACircleV3_2_PaperScale

namespace NoFourCircle.PaperScale
open NibbleProcess NibbleSchedule

private theorem out_cons {A : Type} (d : Draw (List A)) (a : A) (xs : List A)
    (rest : ∀ z∈d.atoms,z.1.Sublist xs) :
    ∀ z∈(d.bind (fun ys => .pure (a::ys))).atoms, z.1.Sublist (a::xs) := by
  induction d with
  | pure v =>
    intro z hz
    obtain rfl : z=(a::v,1) := by simpa [Draw.atoms,Draw.bind] using hz
    exact (rest (v,1) (by simp [Draw.atoms])).cons₂ _
  | flip p hp h t ih it =>
    intro z hz
    change z∈_++_ at hz
    rcases List.mem_append.mp hz with l|r
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp l
      exact ih (fun z hz=>rest (z.1,p*z.2) (List.mem_append_left _
        (List.mem_map.mpr ⟨z,hz,rfl⟩))) q hq
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
      exact it (fun z hz=>rest (z.1,(1-p)*z.2) (List.mem_append_right _
        (List.mem_map.mpr ⟨z,hz,rfl⟩))) q hq

private theorem supported {A : Type} (xs : List A) (p : ℚ) (h : 0≤p ∧ p≤1) :
    ∀z∈(randomSubset xs (fun _=>p) (fun _=>h)).atoms,z.1.Sublist xs := by
  induction xs with
  | nil =>
    intro z hz
    obtain rfl : z=([],1) := by simpa [randomSubset,Draw.atoms] using hz
    exact List.Sublist.refl _
  | cons a xs ih =>
    intro z hz
    change z∈_++_ at hz
    rcases List.mem_append.mp hz with l|r
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp l
      exact out_cons _ _ _ ih q hq
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
      exact (ih q hq).cons _

/-- The list of independent proposals itself is a matching in rank zero. -/
def independentLaw (G : FiniteTypedHypergraph) (emptyEdges : ∀e,G.verticesOf e=[])
    (p : ℚ) (valid : 0≤p ∧ p≤1) : G.MatchingLaw :=
  let idx := List.finRange G.edgeCount
  let tree := randomSubset idx (fun _=>p) (fun _=>valid)
  { atoms := tree.atoms
    nonnegative := tree.positive
    totalMass := tree.normalized
    matching := by
      intro z hz
      refine ⟨(List.nodup_finRange _).sublist (supported idx p valid z hz),?_⟩
      intro e _ f _ _ v hv
      simp [emptyEdges] at hv }

private theorem sum_formula {G : FiniteTypedHypergraph} (l : G.MatchingLaw) (es : List G.Edge) :
    G.inclusionProbability l es=
      (l.atoms.map (fun z=> z.2*indicator (G.includes es z.1))).sum := by
  unfold FiniteTypedHypergraph.inclusionProbability
  generalize l.atoms=xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    change (if G.includes es a.1 then a.2 else 0)+_ = a.2*indicator (G.includes es a.1)+(xs.map (fun z=>z.2*indicator (G.includes es z.1))).sum
    rw [ih]
    cases G.includes es a.1 <;> simp only [indicator,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one]

private theorem scale_list {A : Type} (xs : List A) (f : A→ℚ) (c : ℚ) :
    (xs.map (fun z=>c*f z)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,mul_add]

private theorem expect_formula {A : Type} (d : Draw A) (f : A→ℚ) :
    d.expect f=(d.atoms.map (fun z=>z.2*f z.1)).sum := by
  induction d with
  | pure a => simp [Draw.atoms,Draw.expect]
  | flip p hp x y ix iy =>
    simp only [Draw.atoms,Draw.expect,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      mul_assoc,scale_list,ix,iy]

private def req {A : Type} [DecidableEq A] (es : List A) (e : A) : Option Bool :=
  if e∈es then some true else none

private theorem cylinder_formula {A : Type} [DecidableEq A] (idx es : List A) (p : ℚ) :
    Nibble.cylinder (idx.map (fun e=>⟨p,req es e⟩)) =
      p^(idx.filter (fun e=>decide (e∈es))).length := by
  induction idx with
  | nil => simp [Nibble.cylinder]
  | cons e t ih =>
    simp only [List.map_cons,Nibble.cylinder_cons,ih]
    by_cases h : e∈es
    · simp [req,h,pow_succ,mul_comm]
    · simp [req,h]

private theorem target_count {G : FiniteTypedHypergraph} (es : List G.Edge) (nd : es.Nodup) :
    ((List.finRange G.edgeCount).filter (fun e=>decide (e∈es))).length=es.length := by
  apply List.Perm.length_eq
  apply List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd |>.2
  simp

/-- Every prescribed set of distinct edges has inclusion probability
p to the power of its cardinality under the normalized finite law. -/
theorem independent_inclusion (G : FiniteTypedHypergraph) (emptyEdges : ∀e,G.verticesOf e=[])
    (p : ℚ) (h : 0≤p ∧ p≤1) (es : List G.Edge) (nd : es.Nodup) :
    G.inclusionProbability (independentLaw G emptyEdges p h) es=p^es.length := by
  let idx := List.finRange G.edgeCount
  let tree := randomSubset idx (fun _=>p) (fun _=>h)
  have same (L : List G.Edge) : G.includes es L=satisfies idx (req es) (fun e=>decide (e∈L)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [FiniteTypedHypergraph.includes,satisfies,List.all_eq_true,idx,List.mem_finRange,
      true_implies,decide_eq_true_eq]
    constructor
    · intro incl e
      by_cases m : e∈es
      · simpa [req,m,Nibble.allows] using incl e m
      · simp [req,m,Nibble.allows]
    · intro incl e m
      simpa [req,m,Nibble.allows] using incl e
  rw [sum_formula]
  change (tree.atoms.map (fun z=>z.2*indicator (G.includes es z.1))).sum=_
  rw [←expect_formula tree (fun L=>indicator (G.includes es L))]
  simp_rw [same]
  rw [randomSubset_cylinder idx (List.nodup_finRange _) _ _ _,cylinder_formula,target_count es nd]

/-- At rank zero every fixed-slot edge is empty. Independent Bernoulli
sampling gives the same deterministic intensity and exact inclusion
probabilities, for every cutoff. -/
theorem zero_uniform {n : ℕ} (w : Window n) {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {d : ℝ} {u : G.VertexType→ℝ} (data : Data n G k d u)
    (rankZero : (canonicalSlots G k).length=0) (eps : ℚ) (e0 : 0≤eps) (cutoff : ℕ) :
    ∃ l : G.MatchingLaw, G.UniformMatchingLaw l (paperIntensity n (canonicalSlots G k) u d) eps cutoff := by
  let S := paperIntensity n (canonicalSlots G k) u d
  have valid := intensity_valid w data
  change 0≤S ∧ S≤1 at valid
  have emptyEdges (e : G.Edge) : G.verticesOf e=[] := List.length_eq_zero_iff.mp
    ((NibbleScale.length_of_fixed G k data.fixed e).trans rankZero)
  refine ⟨independentLaw G emptyEdges S valid,valid.1,e0,?_⟩
  intro es h _
  change (1-eps)*S^es.length≤_ ∧ _≤(1+eps)*S^es.length
  rw [independent_inclusion G emptyEdges S valid es h.1]
  have b := mul_nonneg e0 (pow_nonneg valid.1 es.length)
  constructor <;> linarith only [b]

end NoFourCircle.PaperScale
