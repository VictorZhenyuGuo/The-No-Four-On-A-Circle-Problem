import NoFourOnACircleV3_2_ProbeCost
/-! # Complete two-layer line records, including the empty alternatives -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots LineRecords
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def marked (tag : Bool) (u : Site) (c : ℚ) : Monomial :=
  if tag then ⟨∅,{u},c⟩ else ⟨{u},∅,c⟩

private theorem marked_score (S T : List Site) (tag : Bool) (u : Site) (c : ℚ) :
    score S T (marked tag u c)=if u∈(if tag then T else S) then c else 0 := by
  unfold score
  split <;> rename_i h
  · change (∀p∈(marked tag u c).first,p∈S) ∧ (∀p∈(marked tag u c).second,p∈T) at h
    cases tag <;> simp_all [marked]
  · change ¬ ((∀p∈(marked tag u c).first,p∈S) ∧ (∀p∈(marked tag u c).second,p∈T)) at h
    cases tag <;> simp_all [marked]

private theorem constant_score (S T : List Site) : score S T ⟨∅,∅,1⟩=1 := by
  unfold score
  split
  · rfl
  · rename_i h
    change ¬ ((∀p∈(∅:Finset Site),p∈S) ∧ (∀p∈(∅:Finset Site),p∈T)) at h
    simp at h

def optionPoly (line : Finset Site) (tag : Bool) : Option Site → Poly
  | none => ⟨∅,∅,1⟩ :: line.toList.map (fun u=>marked tag u (-1))
  | some u => [marked tag u 1]

private theorem unique_find (G : List Site) (f : Site→Bool) (line : Finset Site)
    (cover : ∀x∈G, f x=true →x∈line) (all_on : ∀x∈line,f x=true)
    (uniq : ∀x∈G, f x=true →∀y∈G,f y=true→x=y) :
    (∀x∈line,x∈G ↔ G.find? f=some x) ∧ (∀x,G.find? f=some x→x∈line) := by
  refine ⟨?_,fun x h=>cover x (List.mem_of_find?_eq_some h) (List.find?_some h)⟩
  intro x hx
  refine ⟨?_,List.mem_of_find?_eq_some⟩
  intro hg
  cases e : G.find? f with
  | none =>
    have c := List.find?_eq_none.mp e x hg
    simp [all_on x hx] at c
  | some y =>
    exact congrArg some (uniq y (List.mem_of_find?_eq_some e) (List.find?_some e) x hg (all_on x hx))

private theorem option_eval (S T : List Site) (line : Finset Site) (tag : Bool) (r actual : Option Site)
    (pick : ∀x∈line,x∈(if tag then T else S) ↔ actual=some x)
    (inside : ∀x,actual=some x→x∈line) (supported : ∀x,r=some x→x∈line) :
    eval S T (optionPoly line tag r)=(if actual=r then 1 else 0) := by
  cases r with
  | some u =>
    simp only [optionPoly,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,marked_score]
    simp only [pick u (supported u rfl)]
  | none =>
    simp only [optionPoly,eval,List.map_cons,List.sum_cons,constant_score,List.map_map,Function.comp_def,marked_score]
    rw [←List.sum_toFinset _ line.nodup_toList,Finset.toList_toFinset]
    calc
      _ = 1+∑x∈line,(if actual=some x then (-1:ℚ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro x hx;simp only [pick x hx]
      _ = _ := by
        cases actual with
        | none => simp
        | some v => simp [inside v rfl]

def unpackRecord : Record Site→Option Site × Option Site
  | .empty => (none,none)
  | .first x => (some x,none)
  | .second y => (none,some y)
  | .both x y => (some x,some y)

def recordPoly (line : Finset Site) (r : Record Site) : Poly :=
  times (optionPoly line false (unpackRecord r).1) (optionPoly line true (unpackRecord r).2)

def supportedRecord (line : Finset Site) (r : Record Site) : Prop :=
  (∀x,(unpackRecord r).1=some x→x∈line) ∧ (∀x,(unpackRecord r).2=some x→x∈line)

theorem eval_record (S T : List Site) (board : Finset Site) (d : Direction) (p : Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (oneS : ∀x∈S, aligned d p x=true →∀y∈S,aligned d p y=true→x=y)
    (oneT : ∀x∈T, aligned d p x=true →∀y∈T,aligned d p y=true→x=y)
    (r : Record Site) (support : supportedRecord (board.filter (fun x=>aligned d p x=true)) r) :
    eval S T (recordPoly (board.filter (fun x=>aligned d p x=true)) r)=
      (if actualRecord d p S T=r then 1 else 0) := by
  let line:=board.filter (fun x=>aligned d p x=true)
  have lie (x) (h : x∈line) : aligned d p x=true := (Finset.mem_filter.mp h).2
  have a := unique_find S (aligned d p) line (fun x m e=>Finset.mem_filter.mpr ⟨hS x m,e⟩) lie oneS
  have b := unique_find T (aligned d p) line (fun x m e=>Finset.mem_filter.mpr ⟨hT x m,e⟩) lie oneT
  rw [recordPoly,eval_times, option_eval S T line false _ _ a.1 a.2 support.1,
    option_eval S T line true _ _ b.1 b.2 support.2]
  change (if S.find? (aligned d p)=(unpackRecord r).1 then (1:ℚ) else 0)*
    (if T.find? (aligned d p)=(unpackRecord r).2 then 1 else 0)=_
  have injective : Function.Injective unpackRecord := by
    intro x y h
    cases x <;> cases y <;> simp_all only [unpackRecord,Prod.mk.injEq, Option.some.injEq,
      and_true,true_and,reduceCtorEq,and_false,false_and]
  have observed : unpackRecord (actualRecord d p S T)=(S.find? (aligned d p),T.find? (aligned d p)) := by
    unfold actualRecord
    cases S.find? (aligned d p) <;> cases T.find? (aligned d p) <;> rfl
  by_cases e : actualRecord d p S T=r
  · rw [e] at observed
    have f : S.find? (aligned d p)=(unpackRecord r).1 := (congrArg Prod.fst observed).symm
    have g : T.find? (aligned d p)=(unpackRecord r).2 := (congrArg Prod.snd observed).symm
    rw [if_pos f,if_pos g,if_pos e,one_mul]
  · rw [if_neg e]
    by_cases f : S.find? (aligned d p)=(unpackRecord r).1
    · have g : T.find? (aligned d p)≠(unpackRecord r).2 := by
        intro g
        exact e (injective (observed.trans (Prod.ext f g)))
      simp only [if_neg g,mul_zero]
    · simp only [if_neg f,zero_mul]

private theorem option_degree (line : Finset Site) (tag : Bool) (r : Option Site) :
    bounded (optionPoly line tag r) 1 := by
  intro t ht
  cases r with
  | some x =>
    simp only [optionPoly,List.mem_singleton] at ht
    subst t; cases tag <;> simp [charge,marked]
  | none =>
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [charge]
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      cases tag <;> simp [charge,marked]

theorem record_degree (line : Finset Site) (r : Record Site) : bounded (recordPoly line r) 2 :=
  times_degree (option_degree _ _ _) (option_degree _ _ _)

private def magnitude (n : ℕ) (a : Monomial) := |a.coeff|/(n:ℚ)^charge a

private theorem different_layers (n : ℕ) (a b : Monomial) (ha : a.second=∅) (hb : b.first=∅) :
    magnitude n (mulMon a b)=magnitude n a*magnitude n b := by
  simp [magnitude,charge,mulMon,ha,hb,pow_add,abs_mul,div_mul_div_comm]

private theorem cost_separate (n : ℕ) (P Q : Poly)
    (firstOnly : ∀t∈P,t.second=∅) (secondOnly : ∀t∈Q,t.first=∅) :
    cost (times P Q) n=cost P n*cost Q n := by
  have step (a : Monomial) (ha : a.second=∅) :
      ((Q.map (mulMon a)).map (magnitude n)).sum=magnitude n a*cost Q n := by
    induction Q with
    | nil => simp [cost]
    | cons b Q ih =>
      have tail := ih (fun t h=>secondOnly t (List.mem_cons_of_mem b h))
      change magnitude n (mulMon a b)+((Q.map (mulMon a)).map (magnitude n)).sum=
        magnitude n a*(magnitude n b+cost Q n)
      rw [tail,different_layers n a b ha (secondOnly b List.mem_cons_self),mul_add]
  induction P with
  | nil => simp [times,cost]
  | cons a P ih =>
    have tail := ih (fun t h=>firstOnly t (List.mem_cons_of_mem a h))
    change (((Q.map (mulMon a))++times P Q).map (magnitude n)).sum=
      (magnitude n a+cost P n)*cost Q n
    rw [List.map_append,List.sum_append,step a (firstOnly _ List.mem_cons_self)]
    change _+cost (times P Q) n=_
    rw [tail,add_mul]

private theorem first_only (line : Finset Site) (r : Option Site) :
    ∀t∈optionPoly line false r,t.second=∅ := by
  intro t ht
  cases r with
  | some u =>
    have e : t=marked false u 1 := List.mem_singleton.mp ht
    subst t; rfl
  | none =>
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      rfl

private theorem second_only (line : Finset Site) (r : Option Site) :
    ∀t∈optionPoly line true r,t.first=∅ := by
  intro t ht
  cases r with
  | some u =>
    have e : t=marked true u 1 := List.mem_singleton.mp ht
    subst t; rfl
  | none =>
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      rfl

def slotCost (line : Finset Site) (n : ℕ) : Option Site→ℚ
  | none => 1+line.card/n
  | some _ => 1/n

private theorem cost_option (line : Finset Site) (n : ℕ) (tag : Bool) (r : Option Site) :
    cost (optionPoly line tag r) n=slotCost line n r := by
  cases r with
  | some u => cases tag <;> simp [cost,optionPoly,slotCost,charge,marked]
  | none =>
    cases tag <;> simp [cost,optionPoly,slotCost,charge,marked,div_eq_mul_inv]

/-- The absolute coefficient cost of a shared *complete* record has
one factor of 1/n for every specified old site. Empty labels include their
signed sum over all sites, including the root. -/
theorem record_cost (line : Finset Site) (n : ℕ) (r : Record Site) :
    cost (recordPoly line r) n =
      slotCost line n (unpackRecord r).1*slotCost line n (unpackRecord r).2 := by
  rw [recordPoly,cost_separate _ _ _ (first_only _ _) (second_only _ _),cost_option,cost_option]

def recordSize : Record Site→ℕ
  | .empty => 0
  | .first _ | .second _ => 1
  | .both _ _ => 2

theorem record_cost_bound (line : Finset Site) (n : ℕ) (np : 0<n) (len : line.card≤n) (r : Record Site) :
    cost (recordPoly line r) n≤4/(n:ℚ)^recordSize r := by
  rw [record_cost]
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have q : (line.card:ℚ)/n≤1 := (div_le_one nr).2 (by exact_mod_cast len)
  have q0 : (0:ℚ)≤line.card/n := by positivity
  have nn : (0:ℚ)≤1/n := by positivity
  cases r <;> simp only [unpackRecord,slotCost,recordSize,pow_zero,div_one,pow_one]
  · nlinarith only [mul_nonneg (by linarith only [q] : (0:ℚ)≤1-line.card/n)
      (by linarith only [q0] : (0:ℚ)≤3+line.card/n)]
  · exact (mul_le_mul_of_nonneg_left (by linarith only [q] : (1:ℚ)+line.card/n≤4) nn).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (by linarith only [q] : (1:ℚ)+line.card/n≤4) nn).trans_eq (by ring)
  · rw [div_mul_div_comm,one_mul,←sq]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The two roots can share this record. The uniform error retains the
natural n^{-s(F)} scaling even for either kind of missing mark. -/
theorem fixed_order_common_line {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (line : Finset Site) (len : line.card≤n)
    (r : Record Site) (J : List Test)
    (lengths : ∀t∈J, ((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n)
    (L : Finset Site→Finset Site→ℚ) (ε : ℚ) (ε0 : 0≤ε)
    (inclusion : ∀I Q : Finset Site,I.card+Q.card≤2+3*J.length →
          |SharedProbe.prob O μ S T I Q-L I Q|≤ε/(n:ℚ)^(I.card+Q.card)) :
    let F := fixedOrder (grid n) heavy (recordPoly line r) J
    |(∑o∈O,μ o*eval (S o) (T o) F)-predicted F L|≤
      ε*((((2+3*J.length+2:ℕ):ℚ)^2)^J.length*(4/(n:ℚ)^recordSize r)) :=
  (fixed_order_uniform O μ S T n np heavy _ 2 (record_degree line r) J lengths L ε ε0 inclusion).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (record_cost_bound line n np len r)
      (pow_nonneg (sq_nonneg _) _)) ε0)

/-- The actual zero-one obstruction at one ordinary line and label. -/
def obstruction (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site) (q : Test) : ℚ :=
  ∑u∈board.filter (fun u=>u≠q.root ∧ aligned q.dir q.root u=true),
    (if u∈(if q.label then T else S) then 1 else 0)*(1-vacancy heavy S T (ProbeGraph.axisOf q.root u))

theorem eval_fixed (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) (P : Poly) (J : List Test) :
    eval S T (fixedOrder board heavy P J)=
      (J.map (obstruction board heavy S T)).prod*eval S T P := by
  induction J with
  | nil => simp [fixedOrder]
  | cons q J ih =>
    change eval S T (times (blockPoly board heavy q.root q.dir q.label) (fixedOrder board heavy P J))=_
    rw [eval_times,eval_block board heavy q.root q.dir q.label S T hS hT uniq,ih]
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    rfl

/-- Fixed ordinary tests at arbitrary roots times one shared actual
complete record, with an explicit n^{-s(F)}-relative inclusion error. -/
theorem actual_fixed_order_common_line {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (d : Direction) (p : Site) (r : Record Site)
    (support : supportedRecord ((grid n).filter (fun x=>aligned d p x=true)) r)
    (len : ((grid n).filter (fun x=>aligned d p x=true)).card≤n)
    (hS : ∀o∈O,∀x∈S o,x∈grid n) (hT : ∀o∈O,∀x∈T o,x∈grid n)
    (oneS : ∀o∈O,∀x∈S o, aligned d p x=true →∀y∈S o,aligned d p y=true→x=y)
    (oneT : ∀o∈O,∀x∈T o, aligned d p x=true →∀y∈T o,aligned d p y=true→x=y)
    (axisUnique : ∀o∈O,∀a,∀e∈reflectedPairs (grid n) heavy a,∀f∈reflectedPairs (grid n) heavy a,
      e.1∈S o→e.2∈T o→f.1∈S o→f.2∈T o→e=f)
    (J : List Test) (lengths : ∀t∈J, ((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n)
    (L : Finset Site→Finset Site→ℚ) (ε : ℚ) (ε0 : 0≤ε)
    (inclusion : ∀I Q : Finset Site,I.card+Q.card≤2+3*J.length →
          |SharedProbe.prob O μ S T I Q-L I Q|≤ε/(n:ℚ)^(I.card+Q.card)) :
    let F := fixedOrder (grid n) heavy (recordPoly ((grid n).filter (fun x=>aligned d p x=true)) r) J
    |(∑o∈O,μ o*((J.map (obstruction (grid n) heavy (S o) (T o))).prod*
      (if actualRecord d p (S o) (T o)=r then 1 else 0)))-predicted F L|≤
      ε*((((2+3*J.length+2:ℕ):ℚ)^2)^J.length*(4/(n:ℚ)^recordSize r)) := by
  intro F
  have identity (o) (ho : o∈O) : eval (S o) (T o) F=
      (J.map (obstruction (grid n) heavy (S o) (T o))).prod*
      (if actualRecord d p (S o) (T o)=r then 1 else 0) := by
    dsimp only [F]
    rw [eval_fixed _ _ _ _ (hS o ho) (hT o ho) (axisUnique o ho),eval_record _ _ _ _ _ (hS o ho)
      (hT o ho) (oneS o ho) (oneT o ho) r support]
  have eq := Finset.sum_congr (s₁:=O) rfl (fun o ho=>congrArg (μ o * ·) (identity o ho))
  rw [←eq]
  exact fixed_order_common_line O μ S T n np heavy _ len r J lengths L ε ε0 inclusion

/-- The empty two-label record on a singleton is exactly the test that
the candidate root is new. No matching hypothesis is needed. -/
theorem eval_singleton_empty (S T : List Site) (p : Site) :
    eval S T (recordPoly {p} .empty)= (if p∈S++T then 0 else 1) := by
  have slot (tag : Bool) :
      eval S T (optionPoly {p} tag none)=(if p∈(if tag then T else S) then 0 else 1) := by
    let G:=if tag then T else S
    let actual : Option Site:=if p∈G then some p else none
    have pick : ∀x∈({p}:Finset Site),x∈G ↔ actual=some x := by
      intro x hx;obtain rfl:=Finset.mem_singleton.mp hx
      by_cases h : x∈G <;> simp [actual,h]
    have inside (x) : actual=some x→x∈({p}:Finset Site) := by
      by_cases h : p∈G <;> simp [actual,h,eq_comm]
    have e:=option_eval S T {p} tag none actual pick inside (by simp)
    rw [e]
    change (if actual=none then (1:ℚ) else 0)=(if p∈G then 0 else 1)
    by_cases h : p∈G <;> simp [actual,h]
  rw [recordPoly,eval_times]
  change eval S T (optionPoly {p} false none)*eval S T (optionPoly {p} true none)=_
  rw [slot,slot]
  by_cases f : p∈S <;> by_cases g : p∈T <;> simp [f,g]

end
end NoFourCircle.ThirdLayer.FixedOrder
