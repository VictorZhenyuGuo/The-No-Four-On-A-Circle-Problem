import NoFourOnACircleV3_2_SelectorSlices

/-! # Summing genuine selector sublists through the complete truncation order -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

private theorem left_sum {ι} (J : List ι) (c : ℚ) (f : ι→ℚ) :
    (J.map (fun x=>c*f x)).sum=c*(J.map f).sum:=by
  induction J with
  | nil=>simp
  | cons x X ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem formal_slices {ι} (J : List ι) (g : ι→ℚ) (v : ℕ) (B : ℚ) :
    slice J v (fun T=>B*(T.map g).prod)=B*Bonferroni.elementary (J.map g) v :=by
  have base (J : List ι) (v : ℕ) : slice J v (fun T=>(T.map g).prod)=Bonferroni.elementary (J.map g) v:=by
    induction J generalizing v with
    | nil=>cases v <;> simp [slice,Bonferroni.elementary]
    | cons t J ih=>cases v with
      | zero=>simp [slice,Bonferroni.elementary]
      | succ v=>rw [List.map_cons,Bonferroni.elementary,←ih,←ih]
                simp only [slice,List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,List.prod_cons,left_sum]
  unfold slice
  rw [left_sum,←base]
  rfl

theorem formal_trunc {ι} (J : List ι) (g : ι→ℚ) (k : ℕ) (B : ℚ) :
    truncatedSlices J k (fun T=>B*(T.map g).prod)=B*Bonferroni.alternate (J.map g) k:=by
  induction k with
  | zero=>simp [truncatedSlices,Bonferroni.alternate]
  | succ k ih=>
    rw [truncatedSlices,Finset.sum_range_succ]
    change truncatedSlices J k _+_= _
    rw [ih,formal_slices,Bonferroni.alternate];ring

theorem selector_count (r : ℕ) (e f : Chord) (b : Direction) :
    (allSelectors r e f b).length≤4*(SecondGeometry.directions r).card:=by
  let D := List.finRange (inventory r).length
  have part (x : Site) (D : List (Index r)) : (oneSelectors x b D).length≤2*D.length :=by
    induction D with
    | nil=>simp [oneSelectors]
    | cons i D ih=>
      unfold oneSelectors at ih
      cases k:keepForced b (direction r i) <;> simp only [oneSelectors,List.flatMap_cons,k,Bool.false_eq_true,
        ite_false,ite_true,List.nil_append,List.cons_append,List.length_cons] <;> omega
  have a:=part e.1 D;have z:=part f.1 D
  have eq : (SecondGeometry.directions r).card=(inventory r).length :=by
    change (dirs r).toFinset.card=_
    have nd : (dirs r).Nodup := (Finset.nodup_toList (heavy r)).map point_inj
    rw [List.toFinset_card_of_nodup nd]
    simp only [dirs,List.length_map]
  rw [eq,allSelectors,List.length_append]
  dsimp [D] at a z
  simp only [List.length_finRange] at a z
  omega

private theorem list_error {ι} (J : List ι) (f g : ι→ℚ) (z : ℝ)
    (one : ∀x∈J,((|f x-g x|:ℚ):ℝ)≤z) :
    ((|(J.map f).sum-(J.map g).sum|:ℚ):ℝ)≤(J.length:ℝ)*z:=by
  induction J with
  | nil=>simp
  | cons x xs ih=>
    have rest:=ih (fun i h=>one i (List.mem_cons_of_mem x h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show f x+(xs.map f).sum-(g x+(xs.map g).sum)=(f x-g x)+((xs.map f).sum-(xs.map g).sum) by ring]
    apply ((Rat.cast_le (K:=ℝ)).mpr (abs_add_le ..)).trans
    rw [Rat.cast_add];linarith only [one x List.mem_cons_self,rest]

/-- The absolute errors in the full truncation and in the first omitted
order are summed together; repeated positions in the original list still
contribute with their multiplicities. -/
theorem joint_slice_budget {ι} (J : List ι) (d k : ℕ) (f g : List ι→ℚ) (D : ℝ)
    (D0 : 0≤D) (size : J.length≤4*d)
    (pointwise : ∀T,T.Sublist J→T.length≤k→selectionCount k d*((|f T-g T|:ℚ):ℝ)≤D) :
    ((|truncatedSlices J k f-truncatedSlices J k g|:ℚ):ℝ)+((|slice J k f-slice J k g|:ℚ):ℝ)≤D :=by
  let S:=selectionCount k d
  let z:=D/S
  have sp : 0<S:=by unfold S selectionCount;positivity
  have z0 : 0≤z:=div_nonneg D0 sp.le
  let C:=(4*(d:ℝ)+1)^k*z
  have one (v : ℕ) (vk : v≤k) : ((|slice J v f-slice J v g|:ℚ):ℝ)≤C:=by
    have each (T) (h : T∈J.sublistsLen v) : ((|f T-g T|:ℚ):ℝ)≤z:=by
      have sub:=List.mem_sublistsLen.mp h
      apply (le_div_iff₀ sp).mpr
      simpa only [mul_comm] using pointwise T sub.1 (sub.2.le.trans vk)
    have branch:=list_error (J.sublistsLen v) f g z each
    rw [List.length_sublistsLen] at branch
    apply branch.trans
    apply mul_le_mul_of_nonneg_right _ z0
    have nat:=(Nat.choose_le_pow J.length v).trans ((Nat.pow_le_pow_left (by omega : J.length≤4*d+1) v).trans
       (Nat.pow_le_pow_right (by omega : 0<4*d+1) vk))
    exact_mod_cast nat
  have cut : ((|truncatedSlices J k f-truncatedSlices J k g|:ℚ):ℝ)≤(k:ℝ)*C:=by
    unfold truncatedSlices;rw [←Finset.sum_sub_distrib]
    apply ((Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs ..)).trans
    rw [Rat.cast_sum]
    apply (Finset.sum_le_sum (g:=fun _=>C) ?_).trans_eq
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    · intro v hv;rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact one v (Finset.mem_range.mp hv).le
  apply (add_le_add cut (one k le_rfl)).trans_eq
  calc
    (k:ℝ)*C+C=S*z:=by unfold C S selectionCount;ring
    _=D:=by dsimp only [z];field_simp [sp.ne']

end
end NoFourCircle.ThirdLayer.MergedRootLines
