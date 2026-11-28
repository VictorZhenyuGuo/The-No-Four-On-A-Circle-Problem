import NoFourOnACircleV3_2_FixedOrder
/-! # Absolute coefficient cost of fixed-order ordinary probes

The estimates include all repeated first and second labels. Geometry enters
only through line length and injectivity of each reflection endpoint. -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def marks (I Q : Finset Site) := I.card+Q.card
def nw (b : ℚ) (I Q : Finset Site) := b^(marks I Q)

private theorem repeats {n : ℕ} {heavy : Site→Site→Bool} {a : Axis} (I Q : Finset Site) :
    ((reflectedPairs (grid n) heavy a).filter (fun g=>g.1∈I ∨ g.2∈Q)).card ≤ marks I Q := by
  let A := reflectedPairs (grid n) heavy a
  let x := A.filter (fun g=>g.1∈I)
  let y := A.filter (fun g=>g.2∈Q)
  have xB : x.card≤I.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro g hg; exact (Finset.mem_filter.mp hg).2
    · intro g hg h hh;exact endpoint_injective false (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hh).1
  have yB : y.card≤Q.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro g hg;exact (Finset.mem_filter.mp hg).2
    · intro g hg h hh;exact endpoint_injective true (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hh).1
  have sub : A.filter (fun g=>g.1∈I ∨ g.2∈Q) ⊆ x∪y := by
    intro g h
    obtain ⟨he,m|m⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,m⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,m⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add xB yB))

/-- All reflected probes, including those reusing prescribed old labels. -/
theorem reflection_cost (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (a : Axis)
    (I Q : Finset Site) :
    let b := 1/(n:ℚ)
    (∑g∈reflectedPairs (grid n) heavy a, b^((insert g.1 I).card+(insert g.2 Q).card)) ≤
      (1+(I.card:ℚ)+Q.card)*b^(I.card+Q.card) := by
  let A := reflectedPairs (grid n) heavy a
  let b := 1/(n:ℚ)
  let r := I.card+Q.card
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤1 := (div_le_iff₀ nr).2 (by simpa using n1)
  have pt (g : Chord) (_ : g∈A) : b^((insert g.1 I).card+(insert g.2 Q).card) ≤
      b^(r+2)+(if g.1∈I ∨ g.2∈Q then b^r else 0) := by
    by_cases rep : g.1∈I ∨ g.2∈Q
    · rw [if_pos rep]
      have ex : r≤(insert g.1 I).card+(insert g.2 Q).card :=
        Nat.add_le_add (Finset.card_le_card (Finset.subset_insert _ _)) (Finset.card_le_card (Finset.subset_insert _ _))
      exact (pow_le_pow_of_le_one b0 b1 ex).trans (le_add_of_nonneg_left (pow_nonneg b0 _))
    · rw [if_neg rep,add_zero,Finset.card_insert_of_notMem (fun h=>rep (Or.inl h)),
          Finset.card_insert_of_notMem (fun h=>rep (Or.inr h))]
      apply le_of_eq; congr 1; dsimp [r]; omega
  have sum := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) heavy a).trans (grid_card n)
  have hit : ((A.filter (fun g=>g.1∈I ∨ g.2∈Q)).card:ℚ)≤(I.card:ℚ)+Q.card := by
    exact_mod_cast (repeats (n:=n) (a:=a) (heavy:=heavy) I Q)
  have a1 := mul_le_mul_of_nonneg_right sz (pow_nonneg b0 (r+2))
  have a2 := mul_le_mul_of_nonneg_right hit (pow_nonneg b0 r)
  exact sum.trans ((add_le_add a1 a2).trans_eq (by
    rw [pow_add];dsimp [b,r];field_simp; ring))

def withLine (tag : Bool) (u : Site) (I Q : Finset Site) :=
  if tag then (I,insert u Q) else (insert u I,Q)

theorem line_cost (n : ℕ) (np : 0<n) (l : Finset Site) (len : l.card≤n) (tag : Bool)
    (I Q : Finset Site) :
    let b := 1/(n:ℚ)
    (∑u∈l, nw b (withLine tag u I Q).1 (withLine tag u I Q).2) ≤
      (1+(I.card:ℚ)+Q.card)*nw b I Q := by
  let b := 1/(n:ℚ)
  let p := if tag then Q else I
  let r := marks I Q
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤1 := (div_le_iff₀ nr).2 (by simpa using (show (1:ℚ)≤n by exact_mod_cast np))
  have pt (u : Site) (_ : u∈l) :
      nw b (withLine tag u I Q).1 (withLine tag u I Q).2≤b^(r+1)+(if u∈p then b^r else 0) := by
    cases tag <;> by_cases h : u∈I <;> by_cases k : u∈Q <;>
      simp [withLine,p,h,k,nw,marks,r,Finset.card_insert_of_notMem,Nat.add_right_comm,Nat.add_assoc] <;>
      positivity
  have sum := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
  have hit : (l.filter (fun u=>u∈p)).card≤marks I Q := by
    have small : l.filter (fun u=>u∈p)⊆p := fun _ h=>(Finset.mem_filter.mp h).2
    exact (Finset.card_le_card small).trans (by cases tag <;> simp [p,marks])
  have a1 := mul_le_mul_of_nonneg_right (by exact_mod_cast len : (l.card:ℚ)≤n) (pow_nonneg b0 (r+1))
  have a2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hit : ((l.filter (fun u=>u∈p)).card:ℚ)≤(marks I Q:ℕ)) (pow_nonneg b0 r)
  exact sum.trans ((add_le_add a1 a2).trans_eq (by
    rw [pow_succ];dsimp [b,r,nw,marks];push_cast;field_simp;ring))

/-- A positive ordinary test costs at most (r+1)(r+2) in absolute
coefficients when r tagged sites have already been specified. -/
theorem line_probe_cost (n : ℕ) (np : 0<n) (l : Finset Site) (len : l.card≤n)
    (heavy : Site→Site→Bool) (p : Site) (tag : Bool) (I Q : Finset Site) :
    let b := 1/(n:ℚ)
    let r := (I.card:ℚ)+Q.card
    (∑u∈l,∑g∈reflectedPairs (grid n) heavy (ProbeGraph.axisOf p u),
        b^((insert g.1 (withLine tag u I Q).1).card+(insert g.2 (withLine tag u I Q).2).card)) ≤
      (r+1)*(r+2)*b^(I.card+Q.card) := by
  let b := 1/(n:ℚ)
  let r := (I.card:ℚ)+Q.card
  have b0 : 0≤b := by dsimp [b]; positivity
  have cap (u : Site) : 1+((withLine tag u I Q).1.card:ℚ)+(withLine tag u I Q).2.card≤r+2 := by
    have a := Finset.card_insert_le u I
    have c := Finset.card_insert_le u Q
    cases tag
    · change 1+((insert u I).card:ℚ)+Q.card ≤ r+2
      have h : ((insert u I).card:ℚ)≤I.card+1 := by exact_mod_cast a
      dsimp [r];linarith only [h]
    · change 1+(I.card:ℚ)+(insert u Q).card ≤ r+2
      have h : ((insert u Q).card:ℚ)≤Q.card+1 := by exact_mod_cast c
      dsimp [r];linarith only [h]
  have sum := Finset.sum_le_sum (s:=l) (fun u _=>(reflection_cost n np heavy (ProbeGraph.axisOf p u)
    (withLine tag u I Q).1 (withLine tag u I Q).2).trans
      (mul_le_mul_of_nonneg_right (cap u) (pow_nonneg b0 _)))
  rw [←Finset.mul_sum] at sum
  have line := line_cost n np l len tag I Q
  have ap : 0≤r+2 := by dsimp [r];positivity
  exact sum.trans ((mul_le_mul_of_nonneg_left line ap).trans_eq (by dsimp [nw,r,marks,b];ring))

def listWeight {A : Type} (l : List A) (f : A→ℚ) := (l.map f).sum

theorem distribute {A B : Type} (l : List A) (g : A→List B) (f : B→ℚ) :
    listWeight (l.flatMap g) f=listWeight l (fun a=>listWeight (g a) f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons,listWeight,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem add_lists {A : Type} (l : List A) (f g : A→ℚ) :
    listWeight l (fun t=>f t+g t)=listWeight l f+listWeight l g := by
  induction l with
  | nil => simp [listWeight]
  | cons a l ih =>
    simp only [listWeight,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih];ring

theorem swap_lists {A B : Type} (l : List A) (r : List B) (f : A→B→ℚ) :
    listWeight l (fun a=>listWeight r (f a))=listWeight r (fun b=>listWeight l (fun a=>f a b)) := by
  induction l with
  | nil => simp [listWeight]
  | cons a l ih =>
    change listWeight r (f a)+listWeight l (fun i=>listWeight r (f i))=_
    rw [ih,←add_lists]
    rfl

def cash (n : ℕ) (t : Monomial) := |t.coeff|/(n:ℚ)^charge t

private theorem merged (tag : Bool) (u : Site) (g : Chord) (t : Monomial) (n : ℕ) :
    let z := if tag then (⟨∅,{u},1⟩ : Monomial) else ⟨{u},∅,1⟩
    cash n (mulMon (mulMon z ⟨{g.1},{g.2},1⟩) t) =
      |t.coeff| *(1/(n:ℚ))^((insert g.1 (withLine tag u t.first t.second).1).card+
        (insert g.2 (withLine tag u t.first t.second).2).card) := by
  cases tag <;> simp [cash,mulMon,charge,withLine,Finset.insert_comm,div_eq_mul_inv]

private theorem sum_block (n : ℕ) (heavy : Site→Site→Bool) (p : Site) (d : Direction) (tag : Bool) (t : Monomial) :
    listWeight (blockPoly (grid n) heavy p d tag) (fun x=>cash n (mulMon x t)) =
      |t.coeff| *(∑u∈(grid n).filter (fun u=>u≠p ∧ aligned d p u=true),
        ∑g∈reflectedPairs (grid n) heavy (ProbeGraph.axisOf p u),
        (1/(n:ℚ))^((insert g.1 (withLine tag u t.first t.second).1).card+
        (insert g.2 (withLine tag u t.first t.second).2).card)) := by
  let l := (grid n).filter (fun u=>u≠p ∧ aligned d p u=true)
  rw [blockPoly,distribute,Finset.mul_sum]
  change listWeight l.toList _ = ∑u∈l,_
  unfold listWeight
  rw [←List.sum_toFinset _ l.nodup_toList,Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro u _
  let A := reflectedPairs (grid n) heavy (ProbeGraph.axisOf p u)
  let z : Monomial := if tag then ⟨∅,{u},1⟩ else ⟨{u},∅,1⟩
  have atomEq : atom tag u=[z] := by cases tag <;> rfl
  rw [atomEq]
  simp only [times,List.flatMap_cons,List.flatMap_nil,List.append_nil,occupancyPoly,List.map_map,Function.comp_def]
  rw [Finset.mul_sum]
  change listWeight A.toList _=∑g∈A,_
  unfold listWeight
  rw [←List.sum_toFinset _ A.nodup_toList,Finset.toList_toFinset]
  exact Finset.sum_congr rfl (fun g _=>merged tag u g t n)

theorem list_mono {A : Type} (l : List A) (f g : A→ℚ) (h : ∀x∈l,f x≤g x) :
    listWeight l f≤listWeight l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact add_le_add (h _ List.mem_cons_self) (ih (fun x hx=>h _ (List.mem_cons_of_mem _ hx)))

theorem factor_list {A : Type} (l : List A) (c : ℚ) (f : A→ℚ) :
    listWeight l (fun a=>c*f a)=c*listWeight l f := by
  induction l with
  | nil => simp [listWeight]
  | cons a l ih =>
    simp only [listWeight,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]

theorem block_cost (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (p : Site) (d : Direction) (tag : Bool)
    (P : Poly) (r : ℕ) (size : bounded P r)
    (len : ((grid n).filter (fun u=>u≠p ∧ aligned d p u=true)).card≤n) :
    cost (times (blockPoly (grid n) heavy p d tag) P) n ≤ ((r:ℚ)+1)*((r:ℚ)+2)*cost P n := by
  let E := blockPoly (grid n) heavy p d tag
  let C := ((r:ℚ)+1)*((r:ℚ)+2)
  change listWeight (E.flatMap (fun x=>P.map (mulMon x))) (cash n)≤C*listWeight P (cash n)
  rw [distribute]
  have factor (x) : listWeight (P.map (mulMon x)) (cash n) = listWeight P (fun t=>cash n (mulMon x t)) := by
    simp [listWeight,Function.comp_def]
  simp_rw [factor]
  rw [swap_lists,←factor_list P C]
  apply list_mono
  intro t ht
  rw [sum_block n heavy p d tag t]
  have cap := line_probe_cost n np _ len heavy p tag t.first t.second
  have hR : (t.first.card:ℚ)+t.second.card≤r := by exact_mod_cast size t ht
  have h1 : (t.first.card:ℚ)+t.second.card+1≤r+1 := by linarith
  have h2 : (t.first.card:ℚ)+t.second.card+2≤r+2 := by linarith
  have prod := mul_le_mul h1 h2 (by positivity) (by positivity)
  have b0 : 0≤(1/(n:ℚ))^(t.first.card+t.second.card) := by positivity
  have full := mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_right prod b0)) (abs_nonneg t.coeff)
  exact full.trans_eq (by simp only [C,cash,charge,div_eq_mul_inv,one_mul,inv_pow];ring)

theorem fixed_order_cost (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool)
    (P : Poly) (r : ℕ) (size : bounded P r) (J : List Test)
    (lengths : ∀t∈J, ((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n) :
    cost (fixedOrder (grid n) heavy P J) n ≤
      (((r+3*J.length+2:ℕ):ℚ)^2)^J.length * cost P n := by
  induction J with
  | nil => simp [fixedOrder]
  | cons t J ih =>
    let A := fixedOrder (grid n) heavy P J
    let k := r+3*J.length
    let v : ℚ := (k+2:ℕ)
    let w : ℚ := (r+3*(t::J).length+2:ℕ)
    have n0 : 0≤cost P n := by
      unfold cost
      apply List.sum_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      positivity
    have a := block_cost n np heavy t.root t.dir t.label A k (fixed_order_degree _ _ _ _ size J)
      (lengths t List.mem_cons_self)
    have next := ih (fun x hx=>lengths x (List.mem_cons_of_mem t hx))
    change cost A n≤(v^2)^J.length*cost P n at next
    have smaller : v≤w := by dsimp [v,w,k];simp only [Nat.cast_le];simp
    have v0 : 0≤v := by dsimp [v]; positivity
    have w0 : 0≤w := v0.trans smaller
    have cur : ((k:ℚ)+1)*((k:ℚ)+2)≤w^2 := by
      have vEq : v=(k:ℚ)+2 := by simp [v]
      rw [sq]
      apply mul_le_mul _ _ (by positivity) w0
      · rw [vEq] at smaller; linarith only [smaller]
      · simpa only [vEq] using smaller
    have pows := pow_le_pow_left₀ (sq_nonneg v) (pow_le_pow_left₀ v0 smaller 2) J.length
    have top := next.trans (mul_le_mul_of_nonneg_right pows n0)
    have mo := mul_le_mul_of_nonneg_left top (by positivity : (0:ℚ)≤((k:ℚ)+1)*((k:ℚ)+2))
    apply a.trans (mo.trans ((mul_le_mul_of_nonneg_right cur (mul_nonneg (pow_nonneg (sq_nonneg _) _) n0)).trans_eq ?_))
    change w^2*((w^2)^J.length*cost P n)=(w^2)^(J.length+1)*cost P n
    rw [pow_succ];ring
/-- All actual fixed-order coefficients are controlled uniformly in the
root locations and chosen ordinary directions. Repeated marks cost
once, even across different tests. -/
theorem fixed_order_uniform {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (P : Poly) (r : ℕ) (size : bounded P r)
    (J : List Test) (lengths : ∀t∈J, ((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n)
    (L : Finset Site→Finset Site→ℚ) (ε : ℚ) (ε0 : 0≤ε)
    (inclusion : ∀I Q : Finset Site,I.card+Q.card≤r+3*J.length →
          |SharedProbe.prob O μ S T I Q-L I Q|≤ε/(n:ℚ)^(I.card+Q.card)) :
    let F := fixedOrder (grid n) heavy P J
    |(∑o∈O,μ o*eval (S o) (T o) F)-predicted F L|≤
      ε*((((r+3*J.length+2:ℕ):ℚ)^2)^J.length*cost P n) :=
  (fixed_order_transfer O μ S T (grid n) heavy P r size J L n ε inclusion).trans
    (mul_le_mul_of_nonneg_left (fixed_order_cost n np heavy P r size J lengths) ε0)

end
end NoFourCircle.ThirdLayer.FixedOrder
