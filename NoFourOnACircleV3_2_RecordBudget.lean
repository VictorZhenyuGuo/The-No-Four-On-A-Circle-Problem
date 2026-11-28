import NoFourOnACircleV3_2_CoefficientOps
/-! # Uniform absolute cost of a complete free two-layer line record -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def options (l : Finset Site) := insert none (l.image some)

private theorem list_finite {ι τ : Type} (D : Finset ι) (xs : List τ) (v : ι→τ→ℚ) :
    ∑i∈D,listWeight xs (v i)=listWeight xs (fun x=>∑i∈D,v i x) := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih => simp only [listWeight,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at ih ⊢;rw [ih]

theorem slot_cash (n : ℕ) (np : 0<n) (line : Finset Site) (len : line.card≤n) (tag : Bool) (t : Monomial) :
    (∑o∈options line,rightCash n (optionPoly line tag o) t)≤(3+2*(charge t:ℚ))*cash n t := by
  let U (x : Site):=cash n (mulMon (marked tag x 1) t)
  have sign (x : Site) : cash n (mulMon (marked tag x (-1)) t)=U x := by
    cases tag <;> simp [U,cash,mulMon,marked,charge]
  have unit : cash n (mulMon ⟨∅,∅,1⟩ t)=cash n t := by simp [cash,mulMon,charge]
  have one (x : Site) : rightCash n (optionPoly line tag (some x)) t=U x := by simp [rightCash,listWeight,optionPoly,U]
  have missing : rightCash n (optionPoly line tag none) t=cash n t+∑x∈line,U x := by
    simp only [rightCash,listWeight,optionPoly,List.map_cons,List.sum_cons,unit,List.map_map,Function.comp_def,sign]
    rw [←List.sum_toFinset _ line.nodup_toList,Finset.toList_toFinset]
  have sum : (∑o∈options line,rightCash n (optionPoly line tag o) t)=cash n t+2*(∑x∈line,U x) := by
    rw [options,Finset.sum_insert (by simp),Finset.sum_image (fun _ _ _ _ h=>Option.some.inj h),missing]
    simp only [one];ring
  let b:=1/(n:ℚ)
  have insertMark (x : Site) : U x=|t.coeff| * nw b (withLine tag x t.first t.second).1 (withLine tag x t.first t.second).2 := by
    cases tag <;> simp [U,cash,mulMon,marked,charge,nw,marks,withLine,b,div_eq_mul_inv]
  have cap:=mul_le_mul_of_nonneg_left (line_cost n np line len tag t.first t.second) (abs_nonneg t.coeff)
  have self : cash n t=|t.coeff| * nw b t.first t.second := by simp [cash,charge,b,nw,marks,div_eq_mul_inv]
  rw [sum,self]
  simp_rw [insertMark]
  rw [←Finset.mul_sum]
  change |t.coeff| * _+2*(|t.coeff| * _)≤(3+2*(charge t:ℚ))*(|t.coeff| * _)
  change |t.coeff| * _≤|t.coeff| * ((1+(t.first.card:ℚ)+t.second.card)*nw b t.first t.second) at cap
  simp only [charge,Nat.cast_add]
  linarith only [cap]

theorem option_budget (n : ℕ) (np : 0<n) (line : Finset Site) (len : line.card≤n) (tag : Bool) (Q : Poly) (r : ℕ)
    (size : bounded Q r) :
    (∑o∈options line,cost (times (optionPoly line tag o) Q) n)≤(3+2*(r:ℚ))*cost Q n := by
  simp_rw [insert_cash]
  rw [list_finite]
  change _≤(3+2*(r:ℚ))*listWeight Q (cash n)
  rw [←factor_list]
  apply list_mono
  intro t ht
  have deg : (charge t:ℚ)≤r := by exact_mod_cast size t ht
  have non : 0≤cash n t := by unfold cash;positivity
  exact (slot_cash n np line len tag t).trans (mul_le_mul_of_nonneg_right (by linarith only [deg]) non)

private theorem option_degree (l : Finset Site) (tag : Bool) (o : Option Site) : bounded (optionPoly l tag o) 1 := by
  intro t ht
  cases o with
  | none =>
    rcases List.mem_cons.mp ht with rfl|h
    · simp [charge]
    · obtain ⟨x,_,rfl⟩:=List.mem_map.mp h
      cases tag <;> simp [marked,charge]
  | some x =>
    obtain rfl:=List.mem_singleton.mp ht
    cases tag <;> simp [marked,charge]

theorem all_record_budget (n : ℕ) (np : 0<n) (line : Finset Site) (len : line.card≤n) (Q : Poly) (r : ℕ) (size : bounded Q r) :
    (∑q∈choices line,cost (times (recordPoly line (packRecord q)) Q) n)≤
      (3+2*((r:ℚ)+1))*(3+2*(r:ℚ))*cost Q n := by
  have form (x y : Option Site) : times (recordPoly line (packRecord (x,y))) Q=
      times (optionPoly line false x) (times (optionPoly line true y) Q) := by rw [recordPoly,unpack_pack,times_assoc]
  change (∑q∈(options line)×ˢ(options line),_)≤_
  rw [Finset.sum_product,Finset.sum_comm]
  simp_rw [form]
  have c0 : 0≤3+2*((r:ℚ)+1) := by positivity
  have sum:=Finset.sum_le_sum (s:=options line) (fun (y : Option Site) _=>
    option_budget n np line len false (times (optionPoly line true y) Q) (1+r) (times_degree (option_degree line true y) size))
  rw [←Finset.mul_sum] at sum
  have g:=option_budget n np line len true Q r size
  push_cast at sum
  rw [add_comm (1:ℚ) (r:ℚ)] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_left g c0).trans_eq (by ring))

end
end NoFourCircle.ThirdLayer.FixedOrder
