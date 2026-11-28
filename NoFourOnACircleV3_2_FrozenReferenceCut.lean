import NoFourOnACircleV3_2_FrozenRegular
/-! # Truncation of the exact frozen-line reference experiment on its record scale -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenFunctional {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site)
    (φ : List ℚ→ℚ) :=
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let a:=m.recordDensity b x F/(n:ℚ)^recordSize F
  let h p:= retainedReference m p (.fixed b F) b
  (∑p∈L,∑q∈L,a*(h p*h q)*φ (jointSlots E p q b b))/(n:ℚ)^2

def frozenRootPart {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (p q : ThirdLayer.Site) :=
  let m:=model E
  m.recordDensity b x F/(n:ℚ)^recordSize F*
    (retainedReference m p (.fixed b F) b*retainedReference m q (.fixed b F) b)

theorem frozen_root_cut {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) (p q : ThirdLayer.Site)
    (hp : p∈(grid n).filter (fun y=>aligned b x y=true)) (hq : q∈(grid n).filter (fun y=>aligned b x y=true)) :
    |formalRootTerm E b x F p q-frozenRootPart E b x F p q*Bonferroni.alternate (jointSlots E p q b b) k|≤
    (E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial))/(n:ℚ)^recordSize F := by
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let pin:=m.recordDensity b x F/(n:ℚ)^recordSize F
  let h p:=retainedReference m p (.fixed b F) b
  let v p q := pin*(h p*h q)*Bonferroni.alternate (jointSlots E p q b b) k
  let err:=E.H*referenceCap E.H^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F
  have k0 : (0:ℚ)<k.factorial :=by exact_mod_cast Nat.factorial_pos k
  have h0 : 0≤E.H:=by linarith only [E.width]
  change |formalRootTerm E b x F p q-v p q|≤err
  have pair:=joint_reference_cut E α β gate p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 b b (.fixed b F) (.fixed b F) rfl rfl k
  have z:= (le_div_iff₀ k0).mpr ((mul_comm _ _).le.trans pair)
  have pinCap : |pin|≤E.H/(n:ℚ)^recordSize F := by
    dsimp only [pin];rw [abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) (recordSize F))]
    exact div_le_div_of_nonneg_right (density_cap E α β b hb x F) (by positivity)
  have identity : formalRootTerm E b x F p q-v p q=pin*
      (m.reference p (.fixed b F)*m.reference q (.fixed b F)-h p*h q*Bonferroni.alternate (jointSlots E p q b b) k) := by
    dsimp [formalRootTerm,v,pin,h,m];ring
  rw [identity,abs_mul]
  exact (mul_le_mul pinCap z (abs_nonneg _) (div_nonneg h0 (by positivity))).trans_eq (by dsimp [err];ring)

theorem frozen_formal_cut {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) :
    |frozenPrediction E b x F-frozenFunctional E b x F (fun y=>Bonferroni.alternate y k)|≤
    (E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial))/(n:ℚ)^recordSize F := by
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let pin:=m.recordDensity b x F/(n:ℚ)^recordSize F
  let h p:=retainedReference m p (.fixed b F) b
  let v p q := pin*(h p*h q)*Bonferroni.alternate (jointSlots E p q b b) k
  let err:=E.H*referenceCap E.H^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F
  have k0 : (0:ℚ)<k.factorial :=by exact_mod_cast Nat.factorial_pos k
  have h0 : 0≤E.H:=by linarith only [E.width]
  have ep : 0≤err:=by dsimp [err];positivity
  have c (p) (hp : p∈L) (q) (hq : q∈L) : |formalRootTerm E b x F p q-v p q|≤err := by
    exact frozen_root_cut E α β gate b hb x F k p q hp hq
  have sz : (L.card:ℚ)≤n:=by exact_mod_cast row_length E x b hb
  have le:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) sz 2) ep
  have cap (p) (hp : p∈L) : |(∑q∈L,formalRootTerm E b x F p q)-(∑q∈L,v p q)|≤(L.card:ℚ)*err := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (c p hp)).trans_eq (by simp))
  rw [frozen_prediction_total]
  change |(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2-(∑p∈L,∑q∈L,v p q)/(n:ℚ)^2|≤err
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  have np : (0:ℚ)<n:= by exact_mod_cast E.positive
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum cap).trans
  simpa only [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←sq,mul_comm err] using le

theorem frozen_root_next {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) (p q : ThirdLayer.Site)
    (hp : p∈(grid n).filter (fun y=>aligned b x y=true)) (hq : q∈(grid n).filter (fun y=>aligned b x y=true)) :
    |frozenRootPart E b x F p q*Bonferroni.elementary (jointSlots E p q b b) k|≤
    (E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial))/(n:ℚ)^recordSize F := by
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let pin:=m.recordDensity b x F/(n:ℚ)^recordSize F
  let h p:=retainedReference m p (.fixed b F) b
  let term p q := pin*(h p*h q)*Bonferroni.elementary (jointSlots E p q b b) k
  let err:=E.H*referenceCap E.H^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F
  have h0 : 0≤E.H:=by linarith only [E.width]
  change |term p q|≤err
  let J:=jointSlots E p q b b
  have hpg : p∈grid n:=(Finset.mem_filter.mp hp).1
  have hqg : q∈grid n:=(Finset.mem_filter.mp hq).1
  have valid (y) (hy : y∈J) : 0≤y ∧ y≤1 := by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hy
    exact (List.mem_append.mp ht).elim (valid_slot E α β p hpg b t) (valid_slot E α β q hqg b t)
  have fac : ∀v,Bonferroni.factorial v=v.factorial := by
    intro v;induction v with
    |zero=>rfl
    |succ v ih=>simp only [Bonferroni.factorial,Nat.factorial_succ,ih,Nat.mul_comm]
  have next:=square_ordinary_factorial E α β p q hpg hqg b b k
  change (Bonferroni.factorial k:ℚ)*Bonferroni.elementary J k≤256^k at next
  rw [fac,mul_comm] at next
  have pos:=(abs_nonneg _).trans (Bonferroni.independent_remainder J valid k)
  have ne : |Bonferroni.elementary J k|≤(256:ℚ)^k/k.factorial:=
    (abs_of_nonneg pos).le.trans ((le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr next)
  have hc (z : ThirdLayer.Site) (hz : z∈grid n) : |h z|≤referenceCap E.H :=
    filtered_reference_cap E α β gate z hz _ _ List.filter_sublist
  have cap : |h p*h q|≤(referenceCap E.H)^2 := by
    rw [abs_mul,sq];exact mul_le_mul (hc p hpg) (hc q hqg) (abs_nonneg _) ((abs_nonneg _).trans (hc p hpg))
  have pinCap : |pin|≤E.H/(n:ℚ)^recordSize F := by
    dsimp only [pin];rw [abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) (recordSize F))]
    exact div_le_div_of_nonneg_right (density_cap E α β b hb x F) (by positivity)
  change |pin*(h p*h q)*Bonferroni.elementary J k|≤_
  rw [abs_mul,abs_mul]
  have pn : 0≤E.H/(n:ℚ)^recordSize F:=div_nonneg h0 (pow_nonneg (Nat.cast_nonneg _) _)
  exact (mul_le_mul (mul_le_mul pinCap cap (abs_nonneg _) pn) ne (abs_nonneg _) (mul_nonneg pn (sq_nonneg _))).trans_eq (by dsimp [err];ring)

theorem frozen_formal_next {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) :
    |frozenFunctional E b x F (fun y=>Bonferroni.elementary y k)|≤
    (E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial))/(n:ℚ)^recordSize F := by
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let pin:=m.recordDensity b x F/(n:ℚ)^recordSize F
  let h p:=retainedReference m p (.fixed b F) b
  let term p q := pin*(h p*h q)*Bonferroni.elementary (jointSlots E p q b b) k
  let err:=E.H*referenceCap E.H^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F
  have h0 : 0≤E.H:=by linarith only [E.width]
  have ep : 0≤err:=by dsimp [err];positivity
  have c (p) (hp : p∈L) (q) (hq : q∈L) : |term p q|≤err := by
    exact frozen_root_next E α β gate b hb x F k p q hp hq
  have sz : (L.card:ℚ)≤n:=by exact_mod_cast row_length E x b hb
  have gain:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) sz 2) ep
  change |(∑p∈L,∑q∈L,term p q)/(n:ℚ)^2|≤err
  rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  have np : (0:ℚ)<n:=by exact_mod_cast E.positive
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun p hp=>(Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (c p hp)))).trans
  simpa only [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←sq,mul_comm err] using gain

end
end NoFourCircle.ThirdLayer.SquareReference
