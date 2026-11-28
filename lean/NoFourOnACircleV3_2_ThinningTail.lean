import NoFourOnACircleV3_2_Thinning
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous retained-degree control after clipping

The moment generating function is calculated on the project's finite
sampling tree. The degree test is the actual test of the retained edges.
-/
namespace NoFourCircle.SecondMatching
open NibbleProcess

noncomputable def realMean {α : Type} (f : α→ℝ) : Draw α→ℝ
  | .pure x => f x
  | .flip p _ a b => (p:ℝ)*realMean f a+(1-(p:ℝ))*realMean f b

theorem cast_mean {α : Type} (tree : Draw α) (f : α→ℚ) :
    ((tree.expect f : ℚ):ℝ)=realMean (fun a=>(f a:ℝ)) tree := by
  induction tree with
  | pure _ => rfl
  | flip p hp a b ia ib => simp [Draw.expect,realMean,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,ia,ib]

private theorem integral_bind {α β : Type} (tree : Draw α) (kern : α→Draw β) (f : β→ℝ) :
    realMean f (tree.bind kern)=realMean (fun a=>realMean f (kern a)) tree := by
  induction tree with
  | pure _ => rfl
  | flip p hp a b ia ib => simp [Draw.bind,realMean,ia,ib]

private theorem integral_scale {α : Type} (tree : Draw α) (f : α→ℝ) (c : ℝ) :
    realMean (fun x=>c*f x) tree=c*realMean f tree := by
  induction tree with
  | pure _ => rfl
  | flip p hp a b ia ib => simp [realMean,ia,ib];ring

private theorem integral_le {α : Type} (tree : Draw α) (f g : α→ℝ) (h : ∀x,f x≤g x) :
    realMean f tree≤realMean g tree := by
  induction tree with
  | pure x => exact h x
  | flip p hp a b ia ib =>
    have p0 : 0≤(p:ℝ) := by exact_mod_cast hp.1
    have p1 : (p:ℝ)≤1 := by exact_mod_cast hp.2
    exact add_le_add (mul_le_mul_of_nonneg_left ia p0) (mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr p1))

def meanLoad {α : Type} (xs : List α) (p : α→ℚ) (incident : α→Bool) : ℚ :=
  (xs.map (fun a=>if incident a then p a else 0)).sum

private theorem generating {α : Type} (xs : List α) (p : α→ℚ) (valid : ∀a,0≤p a∧p a≤1)
    (incident : α→Bool) (t : ℝ) :
    realMean (fun ys=>Real.exp (t*(ys.countP incident:ℝ))) (randomSubset xs p valid) ≤
      Real.exp ((meanLoad xs p incident:ℝ)*(Real.exp t-1)) := by
  induction xs with
  | nil => simp [randomSubset,realMean,meanLoad]
  | cons a xs ih =>
    let tr := randomSubset xs p valid
    let f : List α→ℝ := fun ys=>Real.exp (t*(ys.countP incident:ℝ))
    have pp0 : 0≤(p a:ℝ) := by exact_mod_cast (valid a).1
    have pp1 : (p a:ℝ)≤1 := by exact_mod_cast (valid a).2
    change (p a:ℝ)*realMean f (tr.bind (fun ys=>.pure (a::ys)))+(1-(p a:ℝ))*realMean f tr≤_
    rw [integral_bind]
    cases ha : incident a with
    | false =>
      have same : (fun ys=>realMean f (.pure (a::ys)))=f := by
        funext ys; simp [realMean,f,ha]
      rw [same]
      simp [meanLoad,ha] at ih ⊢
      linarith only [ih]
    | true =>
      have same : (fun ys=>realMean f (.pure (a::ys)))=fun ys=> Real.exp t*f ys := by
        funext ys
        simp only [realMean,f,List.countP_cons,ha,↓reduceIte,Nat.cast_add,Nat.cast_one]
        rw [mul_add,mul_one,Real.exp_add,mul_comm]
      rw [same,integral_scale]
      let c := 1+(p a:ℝ)*(Real.exp t-1)
      have cp : 0≤c := by dsimp [c];nlinarith [mul_nonneg pp0 (Real.exp_pos t).le]
      calc
        _ = c*realMean f tr := by dsimp [c];ring
        _ ≤ c*Real.exp ((meanLoad xs p incident:ℝ)*(Real.exp t-1)) := mul_le_mul_of_nonneg_left ih cp
        _ ≤ Real.exp ((p a:ℝ)*(Real.exp t-1)) * Real.exp ((meanLoad xs p incident:ℝ)*(Real.exp t-1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp [c];linarith only [Real.add_one_le_exp ((p a:ℝ)*(Real.exp t-1))]
        _ = _ := by rw [←Real.exp_add];congr 1;simp [meanLoad,ha];ring

/-- Chernoff bound on the original finite independent retention sampler. -/
theorem retained_degree_tail {α : Type} (xs : List α) (p : α→ℚ) (valid : ∀a,0≤p a∧p a≤1)
    (incident : α→Bool) (cap : ℚ) (t : ℝ) (t0 : 0≤t) :
    (((randomSubset xs p valid).expect (fun ys=>indicator (decide (cap < (ys.countP incident:ℚ))))):ℝ)
      ≤ Real.exp ((meanLoad xs p incident:ℝ)*(Real.exp t-1)-t*cap) := by
  let x := randomSubset xs p valid
  let event := fun ys : List α=> indicator (decide (cap < (ys.countP incident:ℚ)))
  let f := fun ys : List α=>Real.exp (t*(ys.countP incident:ℝ))
  have ineq (ys : List α) : Real.exp (t*cap)*(event ys:ℝ)≤f ys := by
    by_cases h : cap < (ys.countP incident:ℚ)
    · have bound : (cap:ℝ)≤(ys.countP incident:ℝ) := by exact_mod_cast h.le
      simpa [event,h,indicator,f] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound t0)
    · simp [event,h,indicator,f,(Real.exp_pos _).le]
  have l := integral_le x _ _ ineq
  rw [integral_scale] at l
  have hi := l.trans (generating xs p valid incident t)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),cast_mean]
  simpa only [mul_comm] using hi

/-- One vertex with clipped mean at most (1+σ)u, checked at (1+2σ)u. -/
theorem clipped_degree_tail {α : Type} (xs : List α) (p : α→ℚ) (valid : ∀a,0≤p a∧p a≤1)
    (incident : α→Bool) (σ u : ℚ) (hs : 0≤σ ∧ σ≤1) (hu : 0≤u)
    (budget : meanLoad xs p incident≤(1+σ)*u) :
    (((randomSubset xs p valid).expect (fun ys=>indicator (decide ((1+2*σ)*u < (ys.countP incident:ℚ))))):ℝ)
      ≤ Real.exp (-((σ:ℝ)^2)*(u:ℝ)/8) := by
  let t : ℝ := (σ:ℝ)/4
  have s0 : 0≤(σ:ℝ) := by exact_mod_cast hs.1
  have s1 : (σ:ℝ)≤1 := by exact_mod_cast hs.2
  have u0 : 0≤(u:ℝ) := by exact_mod_cast hu
  have limited : (meanLoad xs p incident:ℝ)≤(1+(σ:ℝ))*(u:ℝ) := by exact_mod_cast budget
  have t0 : 0≤t := by dsimp [t];linarith
  apply (retained_degree_tail xs p valid incident ((1+2*σ)*u) t t0).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have e1 : 0≤Real.exp t -1 := by linarith only [Real.add_one_le_exp t,t0]
  have t1 : ‖t‖≤1 := by rw [Real.norm_eq_abs,abs_of_nonneg t0];dsimp [t];linarith
  have rem := Real.norm_exp_sub_one_sub_id_le t1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg t0] at rem
  have bound : Real.exp t-1≤t+t^2 := by have := le_trans (le_abs_self _) rem;linarith
  have l := mul_le_mul_of_nonneg_right limited e1
  have g := mul_le_mul_of_nonneg_left bound (mul_nonneg (by linarith : 0≤1+(σ:ℝ)) u0)
  have sign := mul_nonneg (sq_nonneg (σ:ℝ)) (mul_nonneg u0 (sub_nonneg.mpr s1))
  dsimp [t] at *
  nlinarith only [l,g,sign]

private theorem integral_add {α} (T : Draw α) (f g : α→ℝ) :
    realMean (fun x=>f x+g x) T=realMean f T+realMean g T := by
  induction T with
  | pure x => rfl
  | flip p hp a b ia ib => simp [realMean,ia,ib];ring

private theorem integral_zero {α} (T : Draw α) : realMean (fun _=>0) T=0 := by
  induction T with
  | pure x => rfl
  | flip p hp a b ia ib => simp [realMean,ia,ib]

private theorem union_fail {α β} (vs : List β) (T : Draw α) (good : α→β→Bool)
    (A : ℝ) (site : ∀v∈vs,realMean (fun x=>(indicator (!(good x v)):ℝ)) T≤A) :
    realMean (fun x=>(indicator (!(vs.all (good x))):ℝ)) T≤(vs.length:ℝ)*A := by
  induction vs with
  | nil => simp [indicator,integral_zero]
  | cons v vs ih =>
    have one := site v (by simp)
    have rest := ih (fun u hu=>site u (List.mem_cons_of_mem v hu))
    have h := integral_le T (fun x=>(indicator (!((v::vs).all (good x))):ℝ))
      (fun x=>(indicator (!(good x v)):ℝ)+(indicator (!(vs.all (good x))):ℝ)) (by
        intro x
        simp only [List.all_cons]
        cases good x v <;> cases vs.all (good x) <;> norm_num [indicator])
    rw [integral_add] at h
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- Simultaneous upper tail of the actual retained degree check in Section 3.
Each vertex has its own scale u_v = θ_v n/W. -/
theorem simultaneous_clipped_degrees (G : FiniteTypedHypergraph) (xs : List G.Edge)
    (p : G.Edge→ℚ) (valid : ∀a,0≤p a∧p a≤1) (σ umin : ℚ) (u : G.Vertex→ℚ)
    (hs : 0≤σ ∧ σ≤1) (upos : 0≤umin) (floor : ∀v,umin≤u v)
    (clipped : ∀v, meanLoad xs p (fun e=>decide (v∈G.verticesOf e))≤(1+σ)*u v) :
    (((randomSubset xs p valid).expect (fun ys=>indicator
      (!(degreeCheck (⟨[],ys⟩ : State G) (fun v=>(1+2*σ)*u v))))):ℝ) ≤
      (G.vertexCount:ℝ)*Real.exp (-((σ:ℝ)^2)*(umin:ℝ)/8) := by
  let T := randomSubset xs p valid
  let good := fun ys : List G.Edge => fun v : G.Vertex =>
    decide ((ys.countP (fun e=>decide (v∈G.verticesOf e)):ℚ)≤(1+2*σ)*u v)
  rw [cast_mean]
  have h := union_fail (List.finRange G.vertexCount) T good
    (Real.exp (-((σ:ℝ)^2)*(umin:ℝ)/8)) (by
      intro v _
      let incidence := fun e : G.Edge => decide (v∈G.verticesOf e)
      have h := clipped_degree_tail xs p valid incidence σ (u v) hs (upos.trans (floor v)) (clipped v)
      rw [cast_mean] at h
      have ev (ys : List G.Edge) : (!(good ys v))=decide ((1+2*σ)*u v < (ys.countP incidence:ℚ)) := by
        apply Bool.eq_iff_iff.mpr
        simp [good,incidence]
      simp only [ev]
      apply h.trans
      apply Real.exp_le_exp.mpr
      have lo : (umin:ℝ)≤(u v:ℝ) := by exact_mod_cast floor v
      nlinarith only [mul_nonneg (sq_nonneg (σ:ℝ)) (sub_nonneg.mpr lo)])
  simpa only [List.length_finRange] using h

end NoFourCircle.SecondMatching
