import NoFourOnACircleV3_1
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NoFourCircle.ThirdLayer
open LineRecords
noncomputable section

def kernelMarks : Record Site→List (Bool×Site)
  | .empty => []
  | .first u => [(false,u)]
  | .second u => [(true,u)]
  | .both u v => [(false,u),(true,v)]

theorem factor_special_local (m : Model) (d : Direction) (p : Site) (r : Record Site) (H : ℚ)
    (h1 : 1≤H) (hK : ∀x∈kernelMarks r,x.2≠p→0≤m.K d p x.2 ∧ m.K d p x.2≤H) (c : ∀a,0≤m.compensate a ∧ m.compensate a≤3) :
    0≤m.response d p r false none ∧ m.response d p r false none≤(if special d then 9*H else 1) := by
  let L (r : Record Site) := (kernelMarks r).filter fun x=>decide (x.2≠p)
  have eq (r : Record Site) : m.response d p r false none =
      (if special d && !(L r).isEmpty then
        FractionalClipping.total (L r) (fun x=>m.K d p x.2)/((L r).length:ℚ) else 1) *
      Nibble.product ((L r).map (fun x=> (if special d then m.compensate (ProbeGraph.axisOf p x.2) else 1)*1)) := by
    cases r <;> rfl
  rw [eq r]
  have len : (L r).length≤2 := by
    apply (List.length_filter_le _ _).trans
    cases r <;> simp [kernelMarks]
  have hH : 0≤H := (by norm_num : (0:ℚ)≤1).trans h1
  have localK (x) (hx : x∈L r) :=hK x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2)
  generalize hL : L r=xs at *
  have sumD (t : List (Bool×Site)) (sub : ∀x∈t,x∈xs) :
      0≤FractionalClipping.total t (fun x=>m.K d p x.2) ∧
      FractionalClipping.total t (fun x=>m.K d p x.2)≤(t.length:ℚ)*H := by
    induction t with
    | nil => simp [FractionalClipping.total]
    | cons v vs ih =>
      have tail:=ih (fun x hx=>sub x (List.mem_cons_of_mem v hx))
      have val:=localK v (sub v List.mem_cons_self)
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
        Nat.cast_one] at tail ⊢
      constructor <;> linarith only [val.1,val.2,tail.1,tail.2]
  have prodD (t : List (Bool×Site)) :
      0≤Nibble.product (t.map (fun x=>m.compensate (ProbeGraph.axisOf p x.2))) ∧
      Nibble.product (t.map (fun x=>m.compensate (ProbeGraph.axisOf p x.2)))≤(3:ℚ)^t.length := by
    induction t with
    | nil => simp [Nibble.product]
    | cons v vs ih =>
      simp only [List.map_cons,Nibble.product,List.length_cons,pow_succ]
      obtain ⟨lo,hi⟩ := c (ProbeGraph.axisOf p v.2)
      exact ⟨mul_nonneg lo ih.1,(mul_le_mul hi ih.2 ih.1 (by norm_num)).trans_eq (mul_comm _ _)⟩
  have ones (t : List (Bool×Site)) : Nibble.product (t.map (fun _=>(1:ℚ)))=1 := by
    induction t with
    | nil => rfl
    | cons v t ih => simp only [List.map_cons,Nibble.product,ih,mul_one]
  cases sp : special d
  · simp only [Bool.false_and,Bool.false_eq_true,ite_false,mul_one,ones,le_refl,zero_le_one,and_self]
  · simp only [Bool.true_and,ite_true,mul_one]
    let avg := if !xs.isEmpty then FractionalClipping.total xs (fun x=>m.K d p x.2)/(xs.length:ℚ) else 1
    have av : 0≤avg ∧ avg≤H := by
      cases xs with
      | nil => exact ⟨by simp [avg], by simpa [avg] using h1⟩
      | cons v vs =>
        dsimp only [avg,List.isEmpty_cons,Bool.not_false,ite_true]
        have nP : (0:ℚ)<(v::vs).length := by exact_mod_cast (show 0<(v::vs).length by simp)
        exact ⟨div_nonneg (sumD _ (fun _ h=>h)).1 nP.le,(div_le_iff₀ nP).2 ((sumD _ (fun _ h=>h)).2.trans_eq (mul_comm _ _))⟩
    have bound := (prodD xs).2.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) len)
    exact ⟨mul_nonneg av.1 (prodD _).1,(mul_le_mul av.2 bound (prodD _).1 hH).trans_eq (by ring)⟩

theorem factor_special (m : Model) (d : Direction) (p : Site) (r : Record Site) (H : ℚ)
    (h1 : 1≤H) (hK : ∀u,0≤m.K d p u ∧ m.K d p u≤H) (c : ∀a,0≤m.compensate a ∧ m.compensate a≤3) :
    0≤m.response d p r false none ∧ m.response d p r false none≤(if special d then 9*H else 1) :=
  factor_special_local m d p r H h1 (fun x _ _=>hK x.2) c

/-- The actual third-layer weight is bounded at every site, independently
of the rank. At most four factors can contribute 9H; each ordinary
factor contributes at most one. -/
theorem actual_weight_cap (m : Model) (S T : List Site) (p : Site) (H C : ℚ)
    (h1 : 1≤H) (specials : (m.dirs.filter special).length≤4)
    (hK : ∀d∈m.dirs,∀u,0≤m.K d p u ∧ m.K d p u≤H)
    (cc : ∀a,0≤m.compensate a ∧ m.compensate a≤3)
    (den : |(2*m.G p)⁻¹|≤C) : |m.actual S T p|≤C*(9*H)^4 := by
  let factor := fun d=>m.response d p (actualRecord d p S T) false none
  have point (d) (hd : d∈m.dirs) := factor_special m d p (actualRecord d p S T) H h1 (hK d hd) cc
  have hn : 0≤9*H := by linarith only [h1]
  have h9 : 1≤9*H := by linarith only [h1]
  have prod (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      0≤Nibble.product (ds.map factor) ∧
      Nibble.product (ds.map factor)≤(9*H)^(ds.filter special).length := by
    induction ds with
    | nil => simp [Nibble.product]
    | cons d ds ih =>
      obtain ⟨u,v⟩ := ih (fun d hd=>sub d (List.mem_cons_of_mem _ hd))
      obtain ⟨x,y⟩ := point d (sub d List.mem_cons_self)
      change 0≤factor d at x
      change factor d≤(if special d then 9*H else 1) at y
      have nn := mul_nonneg x u
      have rb : 0≤if special d then 9*H else 1 := by split <;> positivity
      have mult := mul_le_mul y v u rb
      cases g : special d
      · simpa only [List.map_cons,Nibble.product,List.filter_cons,g,Bool.false_eq_true,ite_false,
          one_mul] using And.intro nn mult
      · simpa only [List.map_cons,Nibble.product,List.filter_cons,g,ite_true,List.length_cons,
          pow_succ,mul_comm (9*H)] using And.intro nn mult
  have box := prod m.dirs (fun _ h=>h)
  have maxp := box.2.trans (pow_le_pow_right₀ h9 specials)
  have ap : |Nibble.product (m.dirs.map factor)|≤(9*H)^4 := by simpa [abs_of_nonneg box.1] using maxp
  have c0 := (abs_nonneg _).trans den
  have raw : |m.raw S T p|≤C*(9*H)^4 := by
    unfold Model.raw
    rw [div_eq_mul_inv,abs_mul,mul_comm]
    exact mul_le_mul den ap (abs_nonneg _) c0
  unfold Model.actual weight
  split
  · simpa using mul_nonneg c0 (pow_nonneg hn 4)
  · exact raw
/-- The weighted reflected-pair density on one line in the actual model. -/
def ordinaryDensity (m : Model) (d : Direction) (p : Site) : ℚ :=
  FractionalClipping.total ((m.line d p).filter (fun u=>decide (u≠p)))
    (fun u=>m.pairDensity (ProbeGraph.axisOf p u))/(m.n:ℚ)

/-- The paper's denominator bound as a rational inequality, with an
explicit constant depending only on an upper bound for the total ordinary
line density. -/
theorem ordinary_denominator_lower (m : Model) (p : Site) (L : ℕ) (a : 0≤m.first ∧ m.first≤1)
    (b : 0≤m.second ∧ m.second≤1)
    (range : ∀d∈m.dirs,special d=false → 0≤ordinaryDensity m d p ∧ 2*ordinaryDensity m d p≤1)
    (budget : ((m.dirs.filter (fun d=> !special d)).map (fun d=>ordinaryDensity m d p)).sum≤(L:ℚ)) :
    1≤m.G p*(2:ℚ)^(8*L) ∧ |(2*m.G p)⁻¹| ≤ (2:ℚ)^(8*L) := by
  let one (d : Direction) := m.first^2*m.second*ordinaryDensity m d p
  let two (d : Direction) := m.first*m.second^2*ordinaryDensity m d p
  let charges (ds : List Direction) := ds.flatMap (fun d=>if special d then [] else [one d,two d])
  have bounds (d) (hd : d∈m.dirs) (hs : special d=false) :
      (0≤one d ∧ one d≤ordinaryDensity m d p) ∧ (0≤two d ∧ two d≤ordinaryDensity m d p) := by
    have o := (range d hd hs).1
    have f0 := mul_nonneg (sq_nonneg m.first) b.1
    have s0 := mul_nonneg a.1 (sq_nonneg m.second)
    have f1 : m.first^2*m.second≤1 := by
      simpa using mul_le_mul (pow_le_pow_left₀ a.1 a.2 2) b.2 b.1 (by norm_num : (0:ℚ)≤1^2)
    have s1 : m.first*m.second^2≤1 := by
      simpa using mul_le_mul a.2 (pow_le_pow_left₀ b.1 b.2 2) (sq_nonneg m.second) (by norm_num : (0:ℚ)≤1)
    exact ⟨⟨mul_nonneg f0 o,(mul_le_mul_of_nonneg_right f1 o).trans_eq (one_mul _)⟩,
      ⟨mul_nonneg s0 o,(mul_le_mul_of_nonneg_right s1 o).trans_eq (one_mul _)⟩⟩
  have mass (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      (charges ds).sum≤2*((ds.filter (fun d=> !special d)).map (fun d=>ordinaryDensity m d p)).sum := by
    induction ds with
    | nil => simp [charges]
    | cons d ds ih =>
      have next := ih (fun j hj=>sub j (List.mem_cons_of_mem _ hj))
      cases hs : special d
      · obtain ⟨⟨_,x⟩,⟨_,y⟩⟩ := bounds _ (sub d List.mem_cons_self) hs
        simp only [charges,List.flatMap_cons,hs,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,
          List.sum_cons,List.filter_cons,Bool.not_false,ite_true,List.map_cons] at next ⊢
        linarith only [next,x,y]
      · simpa [charges,hs] using next
  have weak (q) (hq : q∈charges m.dirs) : 0≤q ∧ 2*q≤1 := by
    obtain ⟨d,hd,hit⟩ := List.mem_flatMap.mp hq
    cases hs : special d
    · simp [hs] at hit
      obtain ⟨⟨on,ou⟩,⟨tn,tu⟩⟩ := bounds _ hd hs
      have hi := (range _ hd hs).2
      rcases hit with rfl|rfl
      · exact ⟨on,by linarith only [ou,hi]⟩
      · exact ⟨tn,by linarith only [tu,hi]⟩
    · simp [hs] at hit
  let trial := fun d=>if special d then 1 else (1-one d)*(1-two d)
  have eq (ds : List Direction) : Nibble.product ((charges ds).map (fun x=>1-x)) =
      Nibble.product (ds.map trial) := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      cases hs : special d <;> simp only [charges,List.flatMap_cons,hs,Bool.false_eq_true,ite_false,
        ite_true,List.cons_append,List.nil_append,List.map_cons,Nibble.product,trial] at ih ⊢ <;> rw [ih] <;> ring
  have fit := (mass m.dirs (fun _ h=>h)).trans (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℚ)≤2))
  have cut : (charges m.dirs).sum≤((2*L:ℕ):ℚ) := by simpa using fit
  have est := NibbleSchedule.weak_product (charges m.dirs) (2*L) cut weak
  rw [eq] at est
  change 1≤m.G p*(2:ℚ)^(4*(2*L)) at est
  rw [show 4*(2*L)=8*L by omega] at est
  refine ⟨est,?_⟩
  have powPos : (0:ℚ)<2^(8*L) := by positivity
  have gpos : 0<m.G p := by
    by_contra! n
    linarith only [est,mul_nonpos_of_nonpos_of_nonneg n powPos.le]
  rw [abs_of_nonneg (inv_nonneg.mpr (by positivity)),←one_div,div_le_iff₀ (by positivity)]
  nlinarith only [est]
theorem ordinary_denominator (m : Model) (p : Site) (L : ℕ) (a : 0≤m.first ∧ m.first≤1)
    (b : 0≤m.second ∧ m.second≤1)
    (range : ∀d∈m.dirs,special d=false → 0≤ordinaryDensity m d p ∧ 2*ordinaryDensity m d p≤1)
    (budget : ((m.dirs.filter (fun d=> !special d)).map (fun d=>ordinaryDensity m d p)).sum≤(L:ℚ)) :
    |(2*m.G p)⁻¹| ≤ (2:ℚ)^(8*L) :=
  (ordinary_denominator_lower m p L a b range budget).2

end
end NoFourCircle.ThirdLayer
