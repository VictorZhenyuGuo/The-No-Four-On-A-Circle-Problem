import NoFourOnACircleV3_2_SingleReference
/-! # Integrating the three first-moment cutoff comparisons over finite sets of roots -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

def refTailBound (c : ℝ) (n k : ℕ) := 20000*(realWidth c n)^(2000:ℝ)*256^k/(k.factorial:ℝ)
def oneRootError (c : ℝ) (n k : ℕ) := singleSourceBound c n k+refTailBound c n k

theorem single_formal_rate {c n} (E : Construction c n) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    2*((2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial):ℚ):ℝ)≤refTailBound c n k := by
  have hhq : (100:ℚ)≤E.H:=by exact_mod_cast hh
  have hl : (1:ℚ)≤E.H:=by linarith only [hhq]
  have rh : 2≤referenceCap E.H := by
    unfold referenceCap
    have one : 1≤(9*E.H^2)^5:=by apply one_le_pow₀;nlinarith only [one_le_pow₀ hl (n:=2)]
    have base : (2:ℚ)≤2^512:=by norm_num
    exact base.trans (le_mul_of_one_le_right (by positivity) one)
  have rc:=zero_le_one.trans ((by norm_num : (1:ℚ)≤2).trans rh)
  have t : 2*E.H*referenceCap E.H≤E.H*referenceCap E.H^2 := by
    have q:=mul_le_mul_of_nonneg_right rh (mul_nonneg (zero_le_one.trans hl) rc)
    nlinarith only [q]
  have z:=mul_le_mul_of_nonneg_right t (by positivity : (0:ℚ)≤256^k/k.factorial)
  exact (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr z) (by norm_num)).trans (frozen_ref_error E hh k)

/-- Averaging a signed truncation does not spend extra source or
reference probability on signs, nor on cancellations between different roots. -/
private theorem integrated {ι : Type*} (I : Finset ι) (N : ℝ) (np : 0<N) (F G T : ι→ℝ) (e w : ℝ)
    (nn : 0≤e) (card : (I.card:ℝ)/N≤w) (each : ∀i∈I,|F i-G i|≤T i+e) :
    |(∑i∈I,F i)/N-(∑i∈I,G i)/N|≤(∑i∈I,T i)/N+e*w := by
  rw [←sub_div,abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).mpr
  have sum:=Finset.sum_le_sum each
  have tri:=Finset.abs_sum_le_sum_abs (fun i=>F i-G i) I
  rw [Finset.sum_sub_distrib] at tri
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at sum
  have c:=le_of_lt np
  have h:=(div_le_iff₀ np).mp card
  have u:=add_le_add (le_refl (∑i∈I,T i)) (mul_le_mul_of_nonneg_right h nn)
  apply (tri.trans (sum.trans u)).trans_eq
  field_simp

structure RootFamily (ι : Type*) where
  roots : Finset ι
  site : ι→ThirdLayer.Site
  condition : ι→RootCondition

def averageFamily {ι : Type*} (r : RootFamily ι) (N : ℝ) (f : ThirdLayer.Site→RootCondition→ℝ) :=
  (∑i∈r.roots,f (r.site i) (r.condition i))/N

theorem root_integral_discrepancy {ι κ : Type*} {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (b : Direction) (hb : b∈(model E).dirs)
    (r : RootFamily ι) (s : RootFamily κ) (t : ℕ) (N V : ℝ) (np : 0<N) (v0 : 0≤V)
    (rp : ∀i∈r.roots,r.site i∈grid n ∧ (r.condition i).size=t ∧ (r.condition i).support n b)
    (sp : ∀i∈s.roots,s.site i∈grid n ∧ (s.condition i).size=t)
    (cr : (r.roots.card:ℝ)/N≤V) (cs : (s.roots.card:ℝ)/N≤V) :
    let M:=averageFamily r N (fun p a=>(singleMoment E p b a:ℝ))
    let F:=averageFamily s N (fun p a=>(singleRef E p b a:ℝ))
    let P u:=averageFamily r N (fun p a=>singlePinned E p b a k u)
    let Q u:=averageFamily s N (fun p a=>(singleIndependent E p b a k u:ℝ))
    |M-F|≤|P false-Q false|+|P true-Q true|+(oneRootError c n k/(n:ℝ)^t)*V := by
  intro M F P Q
  let D:=(n:ℝ)^t
  let S:=singleSourceBound c n k
  let R:=((2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial):ℚ):ℝ)
  have gate a : |1-(model E).occupancy a|≤1:=by have h:=trial a; rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have D0 : 0≤D:=by dsimp only [D];positivity
  have S0 : 0≤S:=by dsimp [S,singleSourceBound];positivity
  have h0 : 0≤E.H:=by linarith only [E.width]
  have raw : 0≤referenceCap E.H :=by unfold referenceCap;positivity
  have R0 : 0≤R:=by dsimp only [R];exact_mod_cast (show 0≤2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial) by positivity)
  have phys : |M-P false|≤P true+(S/D)*V := by
    apply integrated r.roots N np _ _ _ _ V (div_nonneg S0 D0) cr
    intro i hi
    obtain ⟨hp,sz,ok⟩:=rp i hi
    have bound:=single_source_reduction E law α β (r.site i) hp b hb (r.condition i) ok k rank hh
    rw [sz] at bound;exact bound
  have both (i) (hi : i∈s.roots) :
      |(singleRef E (s.site i) b (s.condition i):ℝ)-((singleIndependent E (s.site i) b (s.condition i) k false:ℚ):ℝ)|≤R/D ∧
      |((singleIndependent E (s.site i) b (s.condition i) k true:ℚ):ℝ)|≤R/D := by
    obtain ⟨hp,sz⟩:=sp i hi
    have z:=single_reference_bounds E α β gate (s.site i) hp b hb (s.condition i) k
    dsimp only at z;rw [sz] at z
    dsimp only [R,D]
    constructor
    · exact_mod_cast z.1
    · exact_mod_cast z.2
  have form : |F-Q false|≤(R/D)*V := by
    have g:=integrated s.roots N np (fun i=>(singleRef E (s.site i) b (s.condition i):ℝ))
      (fun i=>(singleIndependent E (s.site i) b (s.condition i) k false:ℝ)) (fun _=>0) _ V (div_nonneg R0 D0) cs
      (fun i hi=>(both i hi).1.trans_eq (zero_add _).symm)
    simpa only [Finset.sum_const_zero,zero_div,zero_add] using g
  have next : |Q true|≤(R/D)*V := by
    have g:=integrated s.roots N np (fun i=>(singleIndependent E (s.site i) b (s.condition i) k true:ℝ)) (fun _=>0) (fun _=>0)
      _ V (div_nonneg R0 D0) cs (fun i hi=>by simpa only [sub_zero,zero_add] using (both i hi).2)
    simpa only [Finset.sum_const_zero,zero_div,sub_zero,zero_add] using g
  apply combine_discrepancy phys form next
  have rr:=single_formal_rate E hh k
  have h:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add (le_refl S) rr) D0) v0
  change _≤(oneRootError c n k/D)*V
  apply le_trans _ h
  dsimp [oneRootError,R,S]
  ring_nf
  rfl
end
end NoFourCircle.ThirdLayer.SquareReference
