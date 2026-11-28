import NoFourOnACircleV3_3_PrescribedBandwidthMoments
import NoFourOnACircleV3_3_LogarithmicAlteration
import NoFourOnACircleV3_3_LogarithmicSharpThird
import NoFourOnACircleV3_3_GeometricChordLabels
import NoFourOnACircleV3_3_NibbleConditionalSurvival
import NoFourOnACircleV3_3_FixedDeletionSequence
import NoFourOnACircleV3_3_RealSpecialProjection
import NoFourOnACircleV3_3_RealOrdinaryBounds
import NoFourOnACircleV3_3_PaperTheorems
import NoFourOnACircleV3_3_HostConsequences
import NoFourOnACircleV3_3_HostAspectLimit
import NoFourOnACircleV3_3_HostAnalyticLimits
import NoFourOnACircleV3_3_PaperForbidden
import NoFourOnACircleV3_3_PaperOrdinaryBounds
import NoFourOnACircleV3_3_PaperCodegree
import NoFourOnACircleV3_3_HostGenericMomentOrders
import NoFourOnACircleV3_3_HostGenericSquareTransfer
import NoFourOnACircleV3_3_LogarithmicBandwidth

/-! Literal diagonal chord statistics for the introductory overview. -/
namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open JointPattern.Grid RootTestGeometry AxisAssignments.AllLine FirstSource
open TwoColourPopulation PaperPattern RegularDensity CyclicProjection RootTestVariance
open SecondGeometry FirstDirections
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def keys (n : ℕ) : Finset (Bool × ℕ) :=
  (Finset.range n).image (false, ·) ∪ (Finset.range (n+1)).image (true, ·)

def site (n : ℕ) (k : Bool × ℕ) (i : ℕ) : GridPoint :=
  if k.1 then ⟨i, (n-k.2:ℕ)+i⟩ else ⟨(n-k.2:ℕ)+i, i⟩

theorem key_size {n : ℕ} {k : Bool × ℕ} (h : k∈keys n) :
    k.2≤n ∧ (k.1=false → k.2<n) := by
  rcases k with ⟨b,N⟩
  simp only [keys,Finset.mem_union,Finset.mem_image,Prod.mk.injEq,Finset.mem_range] at h
  rcases h with ⟨a,ha,hb,hn⟩|⟨a,ha,hb,hn⟩ <;> subst b <;> subst a <;> simp_all <;> omega

theorem site_on {n : ℕ} {k : Bool × ℕ} (h : k∈keys n) {i : ℕ} (hi : i<k.2) :
    site n k i∈squarePoints n := by
  have bound:=key_size h
  apply mem_rectanglePoints_iff.mpr
  rcases k with ⟨b,N⟩
  cases b <;> simp only [site,Bool.false_eq_true,if_false,if_true]
  all_goals norm_cast; omega

theorem site_parallel (n : ℕ) (k : Bool × ℕ) (i j : ℕ) :
    parallel (JointPattern.Grid.dir .rising) (site n k i) (site n k j) := by
  rcases k with ⟨b,N⟩
  cases b <;> simp [site,parallel,JointPattern.Grid.dir]

theorem site_injective (n : ℕ) (k : Bool × ℕ) : Function.Injective (site n k) := by
  intro i j eq
  rcases k with ⟨b,N⟩
  cases b
  · have z:=congrArg GridPoint.y eq; simpa [site] using z
  · have z:=congrArg GridPoint.x eq; simpa [site] using z

theorem site_address {n : ℕ} {k : Bool × ℕ} (h : k∈keys n) {i : ℕ} (hi : i<k.2) :
    SpecialProjection.address n .rising (site n k i)=k := by
  have bound:=key_size h
  rcases k with ⟨b,N⟩
  cases b <;> simp only [site,Bool.false_eq_true,if_false,if_true,
    SpecialProjection.address,SpecialProjection.straight,SpecialProjection.diag]
  all_goals split_ifs <;> simp_all <;> omega

theorem site_rank {n : ℕ} {k : Bool × ℕ} (h : k∈keys n) {i : ℕ} (hi : i<k.2) :
    SpecialProjection.rankOn n .rising (site n k i)=i := by
  have bound:=key_size h
  rcases k with ⟨b,N⟩
  cases b <;> simp [site,SpecialProjection.rankOn,SpecialProjection.straight,
    SpecialProjection.diag]

theorem site_kernel {n : ℕ} {k : Bool × ℕ} (h : k∈keys n) {i j : ℕ}
    (hi : i<k.2) (hj : j<k.2) (H : ℚ) :
    gridKernel n H (site n k i) (JointPattern.Grid.dir .rising) (site n k j)=
      Kline k.2 (halfBand k.2 H) ((i:ℤ)-(j:ℤ)) := by
  have pi:=site_on h hi
  have pj:=site_on h hj
  have ip : site n k i∈lineSites n (JointPattern.Grid.dir .rising) (site n k i) :=
    List.mem_filter.mpr ⟨pi,by simp [parallel]⟩
  have jp : site n k j∈lineSites n (JointPattern.Grid.dir .rising) (site n k i) :=
    List.mem_filter.mpr ⟨pj,decide_eq_true (site_parallel n k i j)⟩
  have len:=SpecialProjection.coord_size n .rising pi
  rw [site_address h hi] at len
  simp only [SpecialProjection.size,SpecialProjection.diag,if_true] at len
  have ri:=(SpecialProjection.coord_rank n .rising pi ip).trans (site_rank h hi)
  have rj:=(SpecialProjection.coord_rank n .rising pi jp).trans (site_rank h hj)
  simp only [gridKernel,ip,jp,and_self,if_true,len,ri,rj]

theorem coordinates {n : ℕ} (p : GridPoint) (hp : p∈squarePoints n) :
    SpecialProjection.address n .rising p∈keys n ∧
    SpecialProjection.rankOn n .rising p<(SpecialProjection.address n .rising p).2 ∧
    site n (SpecialProjection.address n .rising p) (SpecialProjection.rankOn n .rising p)=p := by
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  rcases p with ⟨x,y⟩
  dsimp only at px xn py yn
  simp only [SpecialProjection.address,SpecialProjection.rankOn,SpecialProjection.straight,
    SpecialProjection.diag,if_true]
  by_cases xy : x>y
  · have mn : min x y=y:=min_eq_right (by omega)
    have nz : 0≤(n:ℤ)-x+y:=by omega
    have nn : (n:ℤ)-x+y<n:=by omega
    rw [if_pos xy,mn]
    constructor
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩
    constructor
    · change y.toNat<((n:ℤ)-x+y).toNat
      omega
    · simp only [site,Bool.false_eq_true,if_false]
      congr 1 <;> simp <;> omega
  · have mn : min x y=x:=min_eq_left (by omega)
    have nz : 0≤(n:ℤ)-y+x:=by omega
    have nn : (n:ℤ)-y+x≤n:=by omega
    rw [if_neg xy,mn]
    constructor
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩
    constructor
    · change x.toNat<((n:ℤ)-y+x).toNat
      omega
    · simp only [site,if_true]
      congr 1 <;> simp <;> omega

theorem sum_keys {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ→M) :
    ∑k∈keys n,f k.2=(∑N∈Finset.range n,f N)+(∑N∈Finset.range (n+1),f N) := by
  have dis : Disjoint ((Finset.range n).image (false, ·)) ((Finset.range (n+1)).image (true, ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,ea⟩:=Finset.mem_image.mp hx
    obtain ⟨b,_,eb⟩:=Finset.mem_image.mp hy
    have := congrArg Prod.fst (ea.trans eb.symm)
    contradiction
  rw [keys,Finset.sum_union dis,Finset.sum_image,Finset.sum_image]
  · intro x _ y _ eq;exact (Prod.mk.inj eq).2
  · intro x _ y _ eq;exact (Prod.mk.inj eq).2

theorem sum_lengths (n : ℕ) : ∑k∈keys n,(k.2:ℚ)=(n:ℚ)^2 := by
  rw [sum_keys]
  have h (m : ℕ) : (∑i∈Finset.range m,(i:ℚ))=(m:ℚ)*((m:ℚ)-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih];push_cast;ring
  rw [h,h];push_cast;ring

theorem sum_squared_lengths (n : ℕ) :
    ∑k∈keys n,(k.2:ℚ)^2=(2*(n:ℚ)^3+n)/3 := by
  rw [sum_keys n (fun N=>(N:ℚ)^2)]
  have h (m : ℕ) : (∑i∈Finset.range m,(i:ℚ)^2)=(m:ℚ)*((m:ℚ)-1)*(2*(m:ℚ)-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih];push_cast;ring
  rw [h,h];push_cast;ring

/-- A literal finite count, using the unique consecutive lattice coordinate
on each rising diagonal; the first endpoint belongs to S and second to T. -/
def oldChords (n : ℕ) (S T : List GridPoint) : ℕ :=
  ∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
    if i≠j ∧ site n k i∈S ∧ site n k j∈T then 1 else 0

def expectedOld {c n} (E : Construction c n) : ℚ :=
  E.population.average (fun o=>(oldChords n o.1 o.2:ℚ))

theorem expected_old_identity {c n} (E : Construction c n) :
    expectedOld E=∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
      if i=j then 0 else E.prob [site n k i] [site n k j] := by
  unfold expectedOld oldChords Population.average Construction.prob
  simp only [Population.average,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  by_cases eq : i=j
  · simp [eq]
  · rw [if_neg eq]
    apply Finset.sum_congr rfl;intro o _
    by_cases one : site n k i∈(E.population.outcome o).1 <;>
      by_cases two : site n k j∈(E.population.outcome o).2 <;>
      simp [occurs,eq,one,two]

theorem single_pair_bound {c n} (E : Construction c n) (law : PatternLaw E)
    (rank : 2≤PaperScale.R n) {k : Bool × ℕ} (hk : k∈keys n) {i j : ℕ}
    (hi : i<k.2) (hj : j<k.2) (ne : i≠j) :
    |(n:ℝ)^2*(E.prob [site n k i] [site n k j]:ℝ)-
      (E.α:ℝ)*(E.β:ℝ)*(Kline k.2 (halfBand k.2 E.H) ((j:ℤ)-(i:ℤ)):ℝ)|≤
      ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
  have one:=site_on hk hi
  have two:=site_on hk hj
  have apart : site n k i≠site n k j:=fun h=>ne (site_injective n k h)
  have comp:=singletons_compatible (r:=PaperScale.R n) _ _ one two apart
  have bd:=law [site n k i] [site n k j] (by simp) (by simp) (by simpa using rank)
  rw [if_pos (by simpa using comp)] at bd
  have kr:=single_column_grid n E.H (directions (PaperScale.R n)) [site n k i] (site n k j)
    (fun e=>List.mem_toFinset.mpr (dirs_special E.window.positiveR e)) (by simpa using comp.2.1)
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton] at kr
  rw [special_pair n E.H _ _ (List.mem_toFinset.mpr one) apart .rising (site_parallel n k j i),
    site_kernel hk hj hi E.H] at kr
  simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,pow_one,kr,
    Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    ThirdLayer.PopulationTransfer.envelope] using bd

def kernelTotal (n : ℕ) (H : ℚ) : ℚ :=
  ∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
    Kline k.2 (halfBand k.2 H) ((j:ℤ)-(i:ℤ))

def kernelOff (n : ℕ) (H : ℚ) : ℚ :=
  ∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
    if i=j then 0 else Kline k.2 (halfBand k.2 H) ((j:ℤ)-(i:ℤ))

theorem kernel_total (n : ℕ) (H : ℚ) : kernelTotal n H=(2*(n:ℚ)^3+n)/3 := by
  rw [←sum_squared_lengths]
  unfold kernelTotal
  apply Finset.sum_congr rfl;intro k _
  rw [Finset.sum_comm]
  have row (j : ℕ) (hj : j∈Finset.range k.2) :
      (∑i∈Finset.range k.2,Kline k.2 (halfBand k.2 H) ((j:ℤ)-(i:ℤ)))=(k.2:ℚ) := by
    have b:=kernel_row_sum (N:=k.2) (by have :=Finset.mem_range.mp hj;omega) (halfBand k.2 H) j
    simpa only [←List.sum_toFinset _ List.nodup_range,List.toFinset_range] using b
  simp_rw [Finset.sum_congr rfl row]
  simp [pow_two]

theorem kernel_defect (n : ℕ) (H : ℚ) (hh : 2<H) :
    0≤kernelTotal n H-kernelOff n H ∧ kernelTotal n H-kernelOff n H≤H*(n:ℚ)^2 := by
  have ident : kernelTotal n H-kernelOff n H=
      ∑k∈keys n,∑i∈Finset.range k.2,Kline k.2 (halfBand k.2 H) 0 := by
    unfold kernelTotal kernelOff
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro k _
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i hi
    rw [←Finset.sum_sub_distrib]
    have e (j : ℕ) : Kline k.2 (halfBand k.2 H) ((j:ℤ)-(i:ℤ))-
        (if i=j then 0 else Kline k.2 (halfBand k.2 H) ((j:ℤ)-(i:ℤ)))=
        if j=i then Kline k.2 (halfBand k.2 H) 0 else 0 := by
      by_cases h : j=i
      · simp [h]
      · simp [h,Ne.symm h]
    simp_rw [e]
    simp [hi]
  rw [ident]
  have bounds (k : Bool×ℕ) (i : ℕ) (hi : i∈Finset.range k.2) :
      0≤Kline k.2 (halfBand k.2 H) 0 ∧ Kline k.2 (halfBand k.2 H) 0≤H := by
    have small:=Finset.mem_range.mp hi
    simpa only [sub_self] using kernel_range (N:=k.2) (by omega) hh small small
  refine ⟨Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun i hi=>(bounds k i hi).1)),?_⟩
  calc
    _≤∑k∈keys n,∑i∈Finset.range k.2,H := by
      apply Finset.sum_le_sum;intro k _
      exact Finset.sum_le_sum (fun i hi=>(bounds k i hi).2)
    _=H*(n:ℚ)^2 := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];rw [←Finset.sum_mul,sum_lengths,mul_comm]

theorem expected_old_pattern_bound {c n} (E : Construction c n) (law : PatternLaw E)
    (rank : 2≤PaperScale.R n) :
    |(n:ℝ)^2*(expectedOld E:ℝ)-(E.α:ℝ)*(E.β:ℝ)*(kernelOff n E.H:ℝ)|≤
      ((2*(n:ℝ)^3+n)/3)*ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
  rw [expected_old_identity]
  unfold kernelOff
  push_cast
  simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
        ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
      apply Finset.sum_le_sum;intro k hk
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro j hj
      by_cases eq : i=j
      · simp only [eq,if_true,Rat.cast_zero,mul_zero,sub_self,abs_zero]
        unfold ThirdLayer.PopulationTransfer.envelope;positivity
      · simpa only [if_neg eq] using single_pair_bound E law rank hk (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
    _=((2*(n:ℝ)^3+n)/3)*ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      simp_rw [←mul_assoc,←pow_two]
      rw [←Finset.sum_mul]
      congr 1
      have h:=congrArg (fun x : ℚ=>(x:ℝ)) (sum_squared_lengths n)
      simpa only [Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h

theorem scalar_center {n : ℕ} (hn : 1≤n) (H : ℚ) (hh : 2<H)
    (a b z δ : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (dp : 0≤δ)
    (pattern : |(n:ℝ)^2*z-a*b*(kernelOff n H:ℝ)|≤((2*(n:ℝ)^3+n)/3)*δ) :
    |z/n-2/3|≤δ+(H:ℝ)/n+1/(3*(n:ℝ)^2)+(2/3)*(1-a*b) := by
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have ab0 : 0≤a*b:=mul_nonneg ha.1 hb.1
  have ab1 : a*b≤1:=by simpa using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ)≤1)
  have defect:=kernel_defect n H hh
  have d0 : (0:ℝ)≤(kernelTotal n H:ℝ)-(kernelOff n H:ℝ):=by exact_mod_cast defect.1
  have d1 : (kernelTotal n H:ℝ)-(kernelOff n H:ℝ)≤(H:ℝ)*(n:ℝ)^2:=by exact_mod_cast defect.2
  have total : (kernelTotal n H:ℝ)=(2*(n:ℝ)^3+n)/3:=by
    have h:=congrArg (fun x:ℚ=>(x:ℝ)) (kernel_total n H)
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using h
  have qbound : (2*(n:ℝ)^3+n)/3≤(n:ℝ)^3:=by
    have sq : (n:ℝ)≤(n:ℝ)^2:=by nlinarith only [n1,sq_nonneg ((n:ℝ)-1)]
    have cb:=mul_le_mul_of_nonneg_left sq np.le
    nlinarith only [cb,sq]
  have pr:=pattern.trans (mul_le_mul_of_nonneg_right qbound dp)
  have defect_bound : |a*b*((kernelTotal n H:ℝ)-(kernelOff n H:ℝ))|≤(H:ℝ)*(n:ℝ)^2:=by
    rw [abs_of_nonneg (mul_nonneg ab0 d0)]
    exact (mul_le_mul_of_nonneg_right ab1 d0).trans (by simpa using d1)
  have center : |(n:ℝ)^2*z-a*b*((2*(n:ℝ)^3+n)/3)|≤(n:ℝ)^3*δ+(H:ℝ)*(n:ℝ)^2 := by
    have eq : (n:ℝ)^2*z-a*b*((2*(n:ℝ)^3+n)/3)=
        ((n:ℝ)^2*z-a*b*(kernelOff n H:ℝ))-a*b*((kernelTotal n H:ℝ)-(kernelOff n H:ℝ)):=by rw [total];ring
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add pr defect_bound)
  have normalized : |z/n-a*b*(2/3+1/(3*(n:ℝ)^2))|≤δ+(H:ℝ)/n := by
    apply (mul_le_mul_iff_right₀ (pow_pos np 3)).mp
    rw [←abs_of_pos (pow_pos np 3),←abs_mul]
    have eq : (z/n-a*b*(2/3+1/(3*(n:ℝ)^2)))*(n:ℝ)^3=(n:ℝ)^2*z-a*b*((2*(n:ℝ)^3+n)/3):=by field_simp
    rw [mul_comm,eq,abs_of_pos (pow_pos np 3)]
    convert center using 1; field_simp
  have correction : |a*b*(2/3+1/(3*(n:ℝ)^2))-2/3|≤(2/3)*(1-a*b)+1/(3*(n:ℝ)^2) := by
    have e : a*b*(2/3+1/(3*(n:ℝ)^2))-2/3= -(2/3)*(1-a*b)+a*b/(3*(n:ℝ)^2):=by ring
    rw [e]
    have x : |-(2/3)*(1-a*b)|=(2/3)*(1-a*b):=by rw [abs_of_nonpos (by nlinarith only [ab1])];ring
    have y : |a*b/(3*(n:ℝ)^2)|≤1/(3*(n:ℝ)^2):=by rw [abs_of_nonneg (by positivity)];gcongr
    exact (abs_add_le _ _).trans (add_le_add (le_of_eq x) y)
  have bound:= (abs_sub_le (z/n) (a*b*(2/3+1/(3*(n:ℝ)^2))) (2/3)).trans (add_le_add normalized correction)
  linarith only [bound]

theorem expected_old_bound {c n} (E : Construction c n) (law : PatternLaw E)
    (rank : 2≤PaperScale.R n) (ha : 0≤E.α ∧ E.α≤1) (hb : 0≤E.β ∧ E.β≤1) :
    |(expectedOld E:ℝ)/n-2/3|≤ThirdLayer.PopulationTransfer.envelope n E.H 2+
      (E.H:ℝ)/n+1/(3*(n:ℝ)^2)+(2/3)*(1-(E.α:ℝ)*(E.β:ℝ)) := by
  apply scalar_center E.positive E.H E.width _ _ _ _
    (by exact_mod_cast ha) (by exact_mod_cast hb) _ (expected_old_pattern_bound E law rank)
  unfold ThirdLayer.PopulationTransfer.envelope;positivity

end
end NoFourCircle.DiagonalOverview
