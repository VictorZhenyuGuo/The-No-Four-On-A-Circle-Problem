import NoFourOnACircleV3_2_FirstMatching
namespace NoFourCircle.FirstSource
open FirstDirections FirstLineGraph RootTestGeometry RootTestVariance SourceMatching RowConditional
noncomputable section
open scoped BigOperators

def point (z : ℤ×ℤ) : GridPoint := ⟨z.1,z.2⟩
def label {n : ℕ} (i : Site n) := point (coordinates i)
def dirs (r : ℕ) := (inventory r).map point

theorem point_inj : Function.Injective point := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (congrArg GridPoint.x h) (congrArg GridPoint.y h)
theorem label_inj {n : ℕ} : Function.Injective (@label n) := point_inj.comp (coordinates_injective n)

theorem board_label (n : ℕ) (x : GridPoint) : x∈squarePoints n ↔ ∃i : Site n, label i=x := by
  rw [squarePoints,mem_rectanglePoints_iff]
  constructor
  · rintro ⟨xn,xh,yn,yh⟩
    let a : Fin n := ⟨x.x.toNat,by omega⟩
    let b : Fin n := ⟨x.y.toNat,by omega⟩
    refine ⟨finProdFinEquiv (a,b),?_⟩
    simp only [label,point,coordinates,Equiv.symm_apply_apply]
    cases x
    simp_all [a,b]
  · rintro ⟨i,rfl⟩
    let a := (finProdFinEquiv.symm i : Fin n × Fin n)
    change 0≤(a.1.val:ℤ) ∧ (a.1.val:ℤ)<(n:ℤ) ∧ 0≤(a.2.val:ℤ) ∧ (a.2.val:ℤ)<(n:ℤ)
    exact ⟨by positivity,by exact_mod_cast a.1.isLt,by positivity,by exact_mod_cast a.2.isLt⟩

theorem compatible_iff (n r : ℕ) (es : List (Site n)) (nd : es.Nodup) :
    gridOK n (dirs r) (es.map label)=true ↔ (firstGraph n r).IsMatching es := by
  have incl : ∀x∈es.map label,x∈squarePoints n := by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact (board_label n _).2 ⟨i,rfl⟩
  have keyEq (d : Fin (inventory r).length) (a b : Site n) :
      parallel (point (direction r d)) (label a) (label b) ↔
      lineLabel (direction r d) a=lineLabel (direction r d) b := by
    rw [label_eq]; unfold parallel point label intercept
    dsimp only [point]
    constructor <;> intro hh <;> linarith
  have ds (d : Fin (inventory r).length) : point (direction r d)∈dirs r :=
    List.mem_map.mpr ⟨_,List.get_mem _ d,rfl⟩
  let key := fun i (p : Site n)=>lineLabel (direction r i) p
  simp only [gridOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨_,no⟩
    refine ⟨nd,?_⟩
    intro a ha b hb ne v va vb
    let d := (finProdFinEquiv.symm v : Fin (inventory r).length × Site n).1
    have ve := (incident key v a).1 va
    have vf := (incident key v b).1 vb
    have bad := (keyEq d a b).2 (ve.trans vf.symm)
    obtain eq|not := no _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
    · exact ne (label_inj eq)
    · exact not _ (ds d) bad
  · intro hm
    refine ⟨incl,?_⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    by_cases eq : a=b
    · exact Or.inl (congrArg label eq)
    · right
      intro d hd p
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
      change direction r i=v at hi
      subst v
      have bad := (keyEq i a b).1 p
      let V := vertex i (key i a)
      have m1 : V∈(graph key).verticesOf a := by
        apply (incident key _ a).2; simp [V,vertex]
      have m2 : V∈(graph key).verticesOf b := by
        apply (incident key _ b).2
        simpa only [V,vertex,Equiv.symm_apply_apply] using bad.symm
      exact hm.2 a ha b hb eq V m1 m2

private abbrev atom {G : FiniteTypedHypergraph} (l : G.MatchingLaw) (i : Fin l.atoms.length) := l.atoms.get i
private theorem prob_total {G : FiniteTypedHypergraph} (l : G.MatchingLaw) :
    ∑ i : Fin l.atoms.length, (atom l i).2=1 := (sum_positions l.atoms Prod.snd).trans l.totalMass

def gridLaw {n r : ℕ} (l : (firstGraph n r).MatchingLaw) : FiniteLaw GridPoint :=
  imageLaw (fun i=>(atom l i).1.map (@label n)) (fun i=>(atom l i).2)
    (fun i=>l.nonnegative _ (List.get_mem _ i)) (prob_total l)

theorem legal_support {n r : ℕ} (l : (firstGraph n r).MatchingLaw) (o : List GridPoint)
    (ho : o∈(gridLaw l).outcomes) : gridOK n (dirs r) o=true := by
  obtain ⟨i,rfl⟩ := image_support _ _ _ _ _ ho
  have m := l.matching _ (List.get_mem l.atoms i)
  exact (compatible_iff n r _ m.1).2 m

theorem inclusion_labels {n r : ℕ} (l : (firstGraph n r).MatchingLaw) (es : List (Site n)) :
    inclusion (gridLaw l) (es.map label)=(firstGraph n r).inclusionProbability l es := by
  unfold inclusion gridLaw
  rw [image_mean,joint_sum,←sum_positions]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold occurs
  have iff : (es.map label).all (fun x=>decide (x∈(atom l i).1.map label))=true ↔
      es.all (fun x=>decide (x∈(atom l i).1))=true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h x hx
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp (h _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      simpa only [label_inj eq] using ha
    · intro h x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨a,h a ha,rfl⟩
  rw [if_congr iff rfl rfl]
  rfl

/-- Reindex by geometric points. The first-layer source-law assumptions
in the polynomial variance tests can be discharged on the square grid. -/
theorem source {n r : ℕ} (l : (firstGraph n r).MatchingLaw) (μ ε : ℚ) (cut : ℕ)
    (uniform : (firstGraph n r).UniformMatchingLaw l μ ε cut) :
      SourceLaw (gridLaw l) (gridOK n (dirs r)) μ ε cut := by
  intro S nd len
  by_cases sub : ∀x∈S,x∈squarePoints n
  · let w (p : {x // x∈S}) := ((board_label n p.val).1 (sub p.val p.property)).choose
    let es := S.attach.map w
    have recover : es.map label=S := by
      have eval (p : {x // x∈S}) : label (w p)=p.val := ((board_label n p.val).1 (sub _ p.property)).choose_spec
      simp only [es,List.map_map,show label ∘ w = Subtype.val from funext eval,List.attach_map_subtype_val]
    have nd' : es.Nodup := by have h := nd; rw [←recover] at h; exact List.Nodup.of_map label h
    have L : es.length=S.length := by simp [es]
    have ar :=  inclusion_labels l es
    rw [recover] at ar
    rw [ar]
    have c := compatible_iff n r es nd'
    rw [recover] at c
    by_cases m : (firstGraph n r).IsMatching es
    · rw [c.mpr m,if_pos rfl]
      simpa only [Envelope,reference,L] using uniform.2.2 es m (L ▸ len)
    · have no : gridOK n (dirs r) S=false := Bool.eq_false_iff.mpr (fun h=>m (c.mp h))
      simp only [no,Bool.false_eq_true,if_false]
      obtain ⟨a,ha,b,hb,ne,bad⟩ : ∃a∈es,∃b∈es,a≠b ∧ ¬(firstGraph n r).EdgeDisjoint a b := by
        by_contra! nogood
        exact m ⟨nd',fun a ha b hb ne=>nogood _ ha _ hb ne⟩
      exact (firstGraph n r).incompatible_inclusion_zero _ _ ha hb ne bad
  · have bad : gridOK n (dirs r) S=false := Bool.eq_false_iff.mpr (by
      intro yes; exact sub (by simpa only [List.all_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp yes).1))
    simp only [bad,Bool.false_eq_true,if_false]
    unfold inclusion gridLaw
    rw [image_mean]
    apply Finset.sum_eq_zero
    intro i _
    have hit : ¬S.all (fun x=>decide (x∈(atom l i).1.map label))=true := by
      intro h
      apply sub
      intro x hx
      obtain ⟨a,_,eq⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp h x hx))
      exact (board_label n x).2 ⟨a,eq⟩
    change (atom l i).2 * (if S.all (fun x=>decide (x∈(atom l i).1.map label))=true then 1 else 0)=0
    rw [if_neg hit,mul_zero]
/-- The input used by the second-layer variance tests, produced by the
actual first matching in the paper's parameter window. -/
theorem first_source : ∀ᶠ n : ℕ in Filter.atTop,
    let R := PaperScale.R n
    let G := firstGraph n R
    let μ := PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _=>1)) (theta R) n
    let ε := NibbleScale.scale (PaperScale.B n) (-51000)
    ∃ L : FiniteLaw GridPoint,
      SourceLaw L (gridOK n (dirs R)) μ ε ((PaperScale.B n)^10001) ∧
      (∀o∈L.outcomes,gridOK n (dirs R) o=true) ∧
      1-12*(n:ℝ)^(-(1/100000):ℝ)≤n*(μ:ℝ) ∧ n*(μ:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ) := by
  filter_upwards [PaperScale.eventually_window,Filter.eventually_ge_atTop 2] with n w large
  obtain ⟨vertices,data⟩ := paper_data w large
  let G := firstGraph n (PaperScale.R n)
  let k := fun _ : G.VertexType=>1
  let μ := PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G k) (theta (PaperScale.R n)) n
  let ε := NibbleScale.scale (PaperScale.B n) (-51000)
  have ex : ∃ l : G.MatchingLaw, G.UniformMatchingLaw l μ ε ((PaperScale.B n)^10001) := by
    by_cases rp : 0<(NibbleSchedule.canonicalSlots G k).length
    · obtain ⟨inp,cap⟩ := PaperScale.paper_input w data rp
      exact ⟨_,UniformNibble.dyadic_uniform inp (w.vertex_bound vertices) cap⟩
    · exact PaperScale.zero_uniform w data (Nat.eq_zero_of_not_pos rp) ε (zpow_nonneg (Nat.cast_nonneg _) _) _
  obtain ⟨l,u⟩ := ex
  exact ⟨gridLaw l,source l μ ε _ u,legal_support l,PaperScale.intensity_original w data⟩
end
end NoFourCircle.FirstSource
