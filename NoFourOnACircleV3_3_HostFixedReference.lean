import NoFourOnACircleV3_3_HostCrossingRecords

/-! # The independent signed expansion with extra fixed line sites -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance HostRegularDensity
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

def pinsOption {ι : Type*} (fixed actual : Option ι) := ∀x,fixed=some x→actual=some x

def fixedWeight {ι : Type*} [DecidableEq ι] (n : ℕ) (r f u : Option ι) : ℚ :=
  if pinsOption f u then |sign r u|/(n:ℚ)^u.toList.length else 0

private theorem fixed_one {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (np : 0<n) (le : Fintype.card ι≤n)
    (r f : Option ι) (distinct : ∀x,r=some x→f≠some x) :
    (∑u,fixedWeight n r f u)≤2/(n:ℚ)^(r.toList.length+f.toList.length) := by
  have h : (0:ℚ)<n:=by exact_mod_cast np
  cases f with
  | none => simpa [fixedWeight,pinsOption] using one_cost n np le r
  | some v =>
    have val : (∑u,fixedWeight n r (some v) u)=|sign r (some v)|/n := by
      rw [Finset.sum_eq_single (some v)]
      · simp [fixedWeight,pinsOption]
      · intro y _ neq;rw [fixedWeight,if_neg (fun yes=>neq (yes v rfl))]
      · simp
    rw [val]
    cases r with
    | none => simp [sign];simpa only [one_div] using div_le_div_of_nonneg_right (by norm_num : (1:ℚ)≤2) h.le
    | some x =>
      have ne : x≠v:=fun eq=>distinct x rfl (congrArg some eq.symm)
      simp [sign,ne];positivity

private theorem single_atom_bound {n host d p} (α β H : ℚ) (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1)
    (hp : 2<H) (u v : Option (line n host d p)) : |atom α β H u v|≤H/(n:ℚ)^size u v := by
  have h1 : 1≤H:=by linarith
  cases u with
  | none => cases v with
            | none => simpa [atom,size] using h1
            | some v => simpa [atom,size,abs_of_nonneg (div_nonneg bp (Nat.cast_nonneg n))] using div_le_div_of_nonneg_right (b1.trans h1) (Nat.cast_nonneg n : (0:ℚ)≤n)
  | some u => cases v with
              | none => simpa [atom,size,abs_of_nonneg (div_nonneg ap (Nat.cast_nonneg n))] using div_le_div_of_nonneg_right (a1.trans h1) (Nat.cast_nonneg n : (0:ℚ)≤n)
              | some v =>
                have kh : 0≤K n host H d u v ∧ K n host H d u v≤H := by unfold K;split;exact HostKernel.host_kernel_bounds n host hp _ _ _;exact ⟨zero_le_one,h1⟩
                change |(α/n)*(β/n)*K n host H d u v|≤H/(n:ℚ)^2
                rw [div_mul_div_comm,div_mul_eq_mul_div,abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg ap bp) kh.1) (by positivity)),pow_two]
                exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right ((mul_le_mul a1 b1 bp zero_le_one).trans_eq (one_mul _)) kh.1).trans (by simpa using kh.2)) (by positivity)

def pinsMatch {ι : Type*} {n host} {r : ι→Demand n host} (e u : ∀i,Entry (r i)) :=
  ∀i,pinsOption (e i).1 (u i).1 ∧ pinsOption (e i).2 (u i).2

/-- A specified group of additional occurrences is charged once per label in
the independent sum even if two of their grid coordinates agree. -/
theorem formal_fixed {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0) (e : ∀i,Entry (r i))
    (fresh : ∀i,(∀x,(r i).first=some x→(e i).1≠some x) ∧ (∀x,(r i).second=some x→(e i).2≠some x))
    (U : Finset (∀i,Entry (r i))) (hit : ∀u∈U,pinsMatch e u) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+arity r e) := by
  let fw i (v : Entry (r i)):=H*fixedWeight n (r i).first (e i).1 v.1*fixedWeight n (r i).second (e i).2 v.2
  have H0 : 0≤H:=by linarith
  have plus {ι' : Type} [DecidableEq ι'] (r' e' u : Option ι') : 0≤fixedWeight n r' e' u := by
    unfold fixedWeight;split;exact div_nonneg (abs_nonneg _) (by positivity);rfl
  have pos i (v : Entry (r i)) : 0≤fw i v:=mul_nonneg (mul_nonneg H0 (plus ..)) (plus ..)
  have bound i : (∑v : Entry (r i),fw i v)≤(4*H)/(n:ℚ)^(size (r i).first (r i).second+size (e i).1 (e i).2) := by
    have N : Fintype.card (line n host (r i).d (r i).p)≤n:=by rw [line_card];exact (HostKernel.line_length_le n host _ _).trans (line_choice_count _ _ (nz i))
    have l:=fixed_one n np N (r i).first (e i).1 (fresh i).1
    have q:=fixed_one n np N (r i).second (e i).2 (fresh i).2
    rw [Fintype.sum_prod_type];dsimp only [fw];simp_rw [←Finset.mul_sum];rw [←Finset.sum_mul,←Finset.mul_sum]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left l H0) q (Finset.sum_nonneg (fun v _=>plus _ _ v)) (by positivity)).trans_eq
    rw [size,size];simp only [pow_add];ring
  have bound' (u) (hu : u∈U) : |coefficient r u*formalEntry α β H r u|≤∏i,fw i (u i) := by
    rw [coefficient,formalEntry,←Finset.prod_mul_distrib,Finset.abs_prod]
    apply Finset.prod_le_prod (fun i _=>abs_nonneg _);intro i _
    have impos:=hit u hu i
    rw [abs_mul,coeff,abs_mul]
    apply (mul_le_mul_of_nonneg_left (single_atom_bound α β H ap a1 bp b1 hp _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    simp only [fw,fixedWeight,if_pos impos.1,if_pos impos.2,size,pow_add];ring
  apply (Finset.sum_le_sum bound').trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _=>Finset.prod_nonneg (fun i _=>pos i (u i)))).trans
  rw [←Fintype.prod_sum fw]
  apply (Finset.prod_le_prod (fun i _=>Finset.sum_nonneg (fun v _=>pos i v)) (fun i _=>bound i)).trans_eq
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,prescribed,dimension]

end
end NoFourCircle.HostFrozenLine
