import NoFourOnACircleV3_2_SourceLaw

/-! # The actual first-layer incidence hypergraph

One edge per grid site. A vertex describes a direction and the least
grid site on a line in that direction. Unused vertex labels have degree
zero. Distinct lines in different directions have at most one point in
common. -/
namespace NoFourCircle.FirstLineGraph
open FiniteTypedHypergraph
noncomputable section
open scoped BigOperators

def vertex {m K : ℕ} (d : Fin m) (c : Fin K) : Fin (m*K) := finProdFinEquiv (d,c)

def graph {m E K : ℕ} (key : Fin m→Fin E→Fin K) : FiniteTypedHypergraph where
  vertexCount := m*K
  typeCount := m
  edgeCount := E
  vertexType v := (finProdFinEquiv.symm v).1
  verticesOf e := (List.finRange m).map (fun d=>vertex d (key d e))
  distinctVertices e := (List.nodup_finRange m).map (by
    intro d f h
    exact congrArg Prod.fst (finProdFinEquiv.injective h))

theorem incident {m E K : ℕ} (key : Fin m→Fin E→Fin K) (v : Fin (m*K)) (e : Fin E) :
    v∈(graph key).verticesOf e ↔ key (finProdFinEquiv.symm v).1 e=(finProdFinEquiv.symm v).2 := by
  obtain ⟨⟨d,c⟩,rfl⟩ := finProdFinEquiv.surjective v
  change _∈(List.finRange m).map _ ↔ _
  simp [vertex]

theorem fixed {m E K : ℕ} (key : Fin m→Fin E→Fin K) : (graph key).FixedSlots (fun _=>1) := by
  intro e i
  unfold typeSlots
  change ((List.finRange m).map _).countP _=1
  rw [List.countP_map]
  have h : ∀x∈List.finRange m, ((fun v=>(decide ((graph key).vertexType v=i))) ∘
      (fun d=>vertex d (key d e))) x = (x==i) := by
    intro x _
    change decide ((finProdFinEquiv.symm (finProdFinEquiv (x,key x e))).1=i)=(x==i)
    rw [Equiv.symm_apply_apply]
    rfl
  rw [List.countP_congr (fun x hx=>by rw [h x hx])]
  exact List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange i)

private theorem count_filter (n : ℕ) (f : Fin n→Bool) :
    (List.finRange n).countP f=(Finset.univ.filter (fun i=>f i=true)).card := by
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter f)]
  congr 1
  ext i
  simp

theorem degree_eq {m E K : ℕ} (key : Fin m→Fin E→Fin K) (d : Fin m) (c : Fin K) :
    (graph key).degree (vertex d c)=(Finset.univ.filter (fun e=>key d e=c)).card := by
  unfold degree
  rw [count_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  simpa only [vertex,Equiv.symm_apply_apply] using incident key (vertex d c) e

theorem codegree_one {m E K : ℕ} (key : Fin m→Fin E→Fin K)
    (cross : ∀ d f, d≠f → ∀x y,key d x=key d y → key f x=key f y → x=y) :
    (graph key).CodegreeCap 1 := by
  intro v w neq
  obtain ⟨⟨d,c⟩,rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective w
  unfold codegree
  rw [count_filter,Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] at hx hy
  have hv (i : Fin m) (b : Fin K) (e : Fin E) (h : vertex i b∈(graph key).verticesOf e) :
      key i e=b := by
    simpa only [vertex,Equiv.symm_apply_apply] using (incident key _ e).mp h
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  have x1 := hv d c x hx1
  have x2 := hv f b x hx2
  have y1 := hv d c y hy1
  have y2 := hv f b y hy2
  by_cases eqn : d=f
  · subst f
    exact (neq (congrArg finProdFinEquiv (Prod.ext rfl (x1.symm.trans x2)))).elim
  · exact cross d f eqn x y (x1.trans y1.symm) (x2.trans y2.symm)

abbrev Site (n : ℕ) := Fin (n*n)
def coordinates {n : ℕ} (p : Site n) : ℤ×ℤ :=
  ((finProdFinEquiv.symm p : Fin n × Fin n).1.val,(finProdFinEquiv.symm p : Fin n × Fin n).2.val)

theorem coordinates_injective (n : ℕ) : Function.Injective (@coordinates n) := by
  intro x y h
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · apply Fin.ext; exact Int.ofNat_inj.mp (congrArg Prod.fst h)
  · apply Fin.ext; exact Int.ofNat_inj.mp (congrArg Prod.snd h)

def intercept {n : ℕ} (d : ℤ×ℤ) (p : Site n) := d.1*(coordinates p).2-d.2*(coordinates p).1

def fiber {n : ℕ} (d : ℤ×ℤ) (p : Site n) := Finset.univ.filter (fun q : Site n=>intercept d q=intercept d p)

private theorem self_mem {n : ℕ} (d : ℤ×ℤ) (p : Site n) : p∈fiber d p := by simp [fiber]
def lineLabel {n : ℕ} (d : ℤ×ℤ) (p : Site n) : Site n := (fiber d p).min' ⟨p,self_mem d p⟩

theorem label_eq {n : ℕ} (d : ℤ×ℤ) (p q : Site n) :
    lineLabel d p=lineLabel d q ↔ intercept d p=intercept d q := by
  constructor
  · intro h
    have a := Finset.min'_mem (fiber d p) ⟨p,self_mem d p⟩
    have b := Finset.min'_mem (fiber d q) ⟨q,self_mem d q⟩
    change lineLabel d p ∈ fiber d p at a
    rw [h] at a
    exact (Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2
  · intro h
    have same : fiber d p=fiber d q := by simp [fiber,h]
    unfold lineLabel
    congr 1

private theorem two_lines {n : ℕ} (d f : ℤ×ℤ) (det : d.1*f.2≠d.2*f.1) (x y : Site n)
    (a : intercept d x=intercept d y) (b : intercept f x=intercept f y) : x=y := by
  apply coordinates_injective
  have X : (d.1*f.2-d.2*f.1)*((coordinates x).1-(coordinates y).1)=0 := by
    unfold intercept at a b
    linear_combination f.1*a-d.1*b
  have Y : (d.1*f.2-d.2*f.1)*((coordinates x).2-(coordinates y).2)=0 := by
    unfold intercept at a b
    linear_combination f.2*a-d.2*b
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp X).resolve_left (sub_ne_zero.mpr det)))
    (sub_eq_zero.mp ((mul_eq_zero.mp Y).resolve_left (sub_ne_zero.mpr det)))

/-- For any list of geometrically distinct directions these are genuine
square-grid edges with one resource in each direction and codegree one. -/
theorem grid_graph {m n : ℕ} (dir : Fin m→ℤ×ℤ)
    (different : ∀ d f, d≠f → (dir d).1*(dir f).2≠(dir d).2*(dir f).1) :
    let G := graph (fun d (p : Site n)=>lineLabel (dir d) p)
    G.FixedSlots (fun _=>1) ∧ G.CodegreeCap 1 := by
  refine ⟨fixed _,codegree_one _ ?_⟩
  intro d f df p q h k
  exact two_lines _ _ (different d f df) p q ((label_eq ..).mp h) ((label_eq ..).mp k)
end
end NoFourCircle.FirstLineGraph
