import NoFourOnACircleV3_3_ArithmeticCircles
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! # Gaussian divisor counting foundations -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
open UniqueFactorizationMonoid
noncomputable section

instance gaussianNormalization : NormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.normalizationMonoid

def gaussianNorm : GaussianInt →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by simp
  map_mul' x y := by simp [Zsqrtd.norm_mul,Int.natAbs_mul]

@[simp] theorem gaussianNorm_zero : gaussianNorm 0=0 := by simp [gaussianNorm]
@[simp] theorem gaussianNorm_eq_zero (z : GaussianInt) : gaussianNorm z=0 ↔ z=0 := by
  simp [gaussianNorm,GaussianInt.norm_eq_zero]

@[simp] theorem gaussianNorm_associated {z w : GaussianInt} (h : Associated z w) :
    gaussianNorm z=gaussianNorm w := by
  change z.norm.natAbs=w.norm.natAbs
  rw [Zsqrtd.norm_eq_of_associated (by norm_num) h]

@[simp] theorem gaussianNorm_normalize (z : GaussianInt) : gaussianNorm (normalize z)=gaussianNorm z :=
  gaussianNorm_associated (normalize_associated z)

@[simp] theorem gaussianNorm_unit (u : GaussianIntˣ) : gaussianNorm u=1 :=
  Zsqrtd.norm_eq_one_iff.mpr u.isUnit

def gaussianBox (N : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(N:ℤ)) N) ×ˢ (Finset.Icc (-(N:ℤ)) N)).image fun z => ⟨z.1,z.2⟩

theorem mem_gaussianBox_of_norm_le (z : GaussianInt) (N : ℕ) (h : gaussianNorm z≤N) :
    z ∈ gaussianBox N := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(z.re,z.im),?_,rfl⟩
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  have hz : z.re^2+z.im^2≤(N:ℤ) := by
    have hh : (gaussianNorm z:ℤ)≤N := by exact_mod_cast h
    change (z.norm.natAbs:ℤ)≤N at hh
    rw [GaussianInt.abs_natCast_norm] at hh
    simpa [Zsqrtd.norm,pow_two] using hh
  have n0 : (0:ℤ)≤N := Int.natCast_nonneg _
  constructor <;> constructor <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im]

/-- The normalized-factor exponent vector together with the unit determines
a Gaussian divisor. -/
theorem gaussian_divisor_card_le (z : GaussianInt) (hz : z≠0)
    (S : Finset GaussianInt) (hS : ∀ w∈S,w∣z) :
    S.card ≤ (gaussianBox 1).card *
      ∏ p ∈ (normalizedFactors z).toFinset, ((normalizedFactors z).count p+1) := by
  classical
  let M := normalizedFactors z
  let P := {p : GaussianInt // p∈M.toFinset}
  let D := {w : GaussianInt // w∈S}
  have dz (w : D) : w.val≠0 := ne_zero_of_dvd_ne_zero hz (hS w.val w.property)
  have df (w : D) : normalizedFactors w.val ≤ M :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (dz w) hz).mp (hS w.val w.property)
  let encode : D → {u : GaussianInt // u∈gaussianBox 1} ×
      ((p : P) → Fin (M.count p.val+1)) := fun w =>
    (⟨normUnit w.val,mem_gaussianBox_of_norm_le _ _ (by simp)⟩,
      fun p => ⟨(normalizedFactors w.val).count p.val,
        Nat.lt_succ_of_le (Multiset.count_le_of_le p.val (df w))⟩)
  have injective : Function.Injective encode := by
    intro w v eq
    have unitEq : (normUnit w.val:GaussianInt)=normUnit v.val :=
      congrArg (fun x => x.1.val) eq
    have factorEq : normalizedFactors w.val=normalizedFactors v.val := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p∈M.toFinset
      · exact congrArg (fun x => (x.2 ⟨p,hp⟩).val) eq
      · have mp : M.count p=0 := Multiset.count_eq_zero.mpr (by simpa using hp)
        have dw := Multiset.count_le_of_le p (df w)
        have dv := Multiset.count_le_of_le p (df v)
        rw [mp] at dw dv
        omega
    have normEq : normalize w.val=normalize v.val := by
      rw [← prod_normalizedFactors_eq (dz w),← prod_normalizedFactors_eq (dz v),factorEq]
    apply Subtype.ext
    rw [normalize_apply,normalize_apply,unitEq] at normEq
    exact mul_right_cancel₀ (Units.ne_zero _) normEq
  have h := Fintype.card_le_of_injective encode injective
  simp only [D,P,Fintype.card_coe,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin] at h
  have prodEq : (∏ p : P,(M.count p.val+1))=∏ p∈M.toFinset,(M.count p+1) :=
    Finset.prod_coe_sort M.toFinset (fun p => M.count p+1)
  exact prodEq ▸ h

/-- The norms of the prime factors recover the norm of the original integer. -/
theorem gaussian_factor_norm_product (z : GaussianInt) (hz : z≠0) :
    (∏ p ∈ (normalizedFactors z).toFinset,
      gaussianNorm p ^ (normalizedFactors z).count p) = gaussianNorm z := by
  classical
  rw [← Finset.prod_multiset_map_count,← map_multiset_prod,prod_normalizedFactors_eq hz,
    gaussianNorm_normalize]

/-- Uniform subpower growth of Gaussian divisor counts. -/
theorem gaussian_divisor_card_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ z : GaussianInt,z≠0 → ∀ S : Finset GaussianInt,
      (∀ w∈S,w∣z) → (S.card:ℝ)≤K*(gaussianNorm z:ℝ)^ε := by
  classical
  let b : ℝ := (2:ℝ)^ε
  have b1 : 1<b := Real.one_lt_rpow (by norm_num) hε
  let C : ℝ := b/(b-1)
  have cp : 0<C := div_pos (lt_trans zero_lt_one b1) (sub_pos.mpr b1)
  have c1 : 1≤C := (le_div_iff₀ (sub_pos.mpr b1)).mpr (by linarith)
  have grow := ((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp grow
  have unitpos : 0<((gaussianBox 1).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,mem_gaussianBox_of_norm_le 1 1 (by simp)⟩
  refine ⟨(gaussianBox 1).card*C^(gaussianBox N).card,mul_pos unitpos (pow_pos cp _),?_⟩
  intro z hz S hS
  let M := normalizedFactors z
  let P := M.toFinset
  let weight : GaussianInt → ℝ := fun p => if gaussianNorm p<N then C else 1
  have localBound (p : GaussianInt) (hp : p∈P) :
      (M.count p:ℝ)+1 ≤ weight p*((gaussianNorm p:ℝ)^(M.count p))^ε := by
    have pp : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    have np : gaussianNorm p≠0 := (gaussianNorm_eq_zero p).not.mpr pp.ne_zero
    have nu : gaussianNorm p≠1 := fun h => pp.not_unit (Zsqrtd.norm_eq_one_iff.mp h)
    have p2 : (2:ℝ)≤gaussianNorm p := by exact_mod_cast (show 2≤gaussianNorm p by omega)
    have powerEq : ((gaussianNorm p:ℝ)^(M.count p))^ε =
        ((gaussianNorm p:ℝ)^ε)^(M.count p) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm,
        Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rw [powerEq]
    by_cases small : gaussianNorm p<N
    · simp only [weight,if_pos small]
      exact (linear_le_geometric b b1 _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤b)
          (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) p2 hε.le) _) cp.le)
    · simp only [weight,if_neg small,one_mul]
      have large : (2:ℝ)≤(gaussianNorm p:ℝ)^ε := hN _ (Nat.le_of_not_gt small)
      calc
        (M.count p:ℝ)+1≤(2:ℝ)^(M.count p) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=M.count p))
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) large _
  have smallCount : (P.filter (fun p => gaussianNorm p<N)).card≤(gaussianBox N).card :=
    Finset.card_le_card (fun p hp => mem_gaussianBox_of_norm_le p N
      (Nat.le_of_lt (Finset.mem_filter.mp hp).2))
  have weights : (∏ p∈P,weight p)≤C^(gaussianBox N).card := by
    simp only [weight,Finset.prod_ite,Finset.prod_const,one_pow,mul_one]
    exact pow_le_pow_right₀ c1 smallCount
  have factors : (∏ p∈P,((gaussianNorm p:ℝ)^(M.count p))^ε)=(gaussianNorm z:ℝ)^ε := by
    rw [Real.finset_prod_rpow P (fun p => (gaussianNorm p:ℝ)^(M.count p))
      (fun p _ => by positivity) ε]
    congr 1
    exact_mod_cast gaussian_factor_norm_product z hz
  have prodBound := Finset.prod_le_prod
    (fun p (_ : p∈P) => by positivity : ∀ p∈P,0≤(M.count p:ℝ)+1) localBound
  rw [Finset.prod_mul_distrib,factors] at prodBound
  have first : (S.card:ℝ)≤(gaussianBox 1).card*∏ p∈P,((M.count p:ℝ)+1) := by
    exact_mod_cast gaussian_divisor_card_le z hz S hS
  have last := mul_le_mul_of_nonneg_right weights
    (Real.rpow_nonneg (Nat.cast_nonneg (gaussianNorm z)) ε)
  calc
    (S.card:ℝ)≤(gaussianBox 1).card*∏ p∈P,((M.count p:ℝ)+1) := first
    _ ≤ (gaussianBox 1).card*(C^(gaussianBox N).card*(gaussianNorm z:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left (prodBound.trans last) unitpos.le
    _ = _ := by ring

/-- The number of integer representations as two squares has subpower growth. -/
theorem sumTwoSquares_card_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ n : ℕ,n≠0 →
      ((sumTwoSquares n).card:ℝ)≤K*(n:ℝ)^ε := by
  classical
  obtain ⟨K,kp,bound⟩ := gaussian_divisor_card_subpower (ε/2) (by linarith)
  refine ⟨K,kp,fun n hn => ?_⟩
  let f : ℤ×ℤ → GaussianInt := fun z => ⟨z.1,z.2⟩
  have fi : Function.Injective f := by
    intro x y eq
    have hx := congrArg Zsqrtd.re eq
    have hy := congrArg Zsqrtd.im eq
    exact Prod.ext hx hy
  have nz : (n:GaussianInt)≠0 := Nat.cast_ne_zero.mpr hn
  have divs : ∀ w∈(sumTwoSquares n).image f,w∣(n:GaussianInt) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have eq := (mem_sumTwoSquares n v).mp hv
    have ne : (f v).norm=(n:ℤ) := by
      simpa [f,Zsqrtd.norm,pow_two] using eq
    refine ⟨star (f v),?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj,ne]
    simp
  have h := bound (n:GaussianInt) nz ((sumTwoSquares n).image f) divs
  rw [Finset.card_image_of_injective _ fi] at h
  have normN : gaussianNorm (n:GaussianInt)=n^2 := by
    simp [gaussianNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two]
  rw [normN,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg n)] at h
  norm_num only [Nat.cast_ofNat] at h
  have e : (2:ℝ)*(ε/2)=ε := by ring
  rwa [e] at h

/-- Lattice points on a circle of bounded chord diameter have a subpower
bound even when the circumradius is arbitrarily large. -/
theorem circle_card_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ (D : ℝ),0<D → ∀ p q : GridPoint,
      triangleQ p q≠0 →
      (p.x:ℝ)^2+(p.y:ℝ)^2≤D^2 →
      (q.x:ℝ)^2+(q.y:ℝ)^2≤D^2 →
      ((p.x:ℝ)-q.x)^2+((p.y:ℝ)-q.y)^2≤D^2 →
      ∀ S : Finset GridPoint,(∀ z∈S,EuclideanSemantics.RealConcyclic origin p q z) →
      (S.card:ℝ)≤K*D^ε := by
  obtain ⟨K,kp,bound⟩ := sumTwoSquares_card_subpower (ε/6) (by linarith)
  refine ⟨K,kp,fun D d0 p q hQ hp hq hpq S hc => ?_⟩
  let T : ℕ := (triangleA p q^2+triangleB p q^2).natAbs
  have tz : T≠0 := by
    apply Int.natAbs_ne_zero.mpr
    exact ne_of_gt (triangle_norm_pos p q hQ)
  have first : (S.card:ℝ)≤(sumTwoSquares T).card := by
    exact_mod_cast circle_card_le_sumTwoSquares p q hQ S hc
  have tval : (T:ℝ)=((triangleA p q^2+triangleB p q^2:ℤ):ℝ) := by
    dsimp [T]
    rw [Nat.cast_natAbs,abs_of_nonneg]
    exact_mod_cast (triangle_norm_pos p q hQ).le
  have tbound : (T:ℝ)≤D^6 := tval ▸ triangle_norm_le_of_diameter p q D hp hq hpq
  have powBound := Real.rpow_le_rpow (Nat.cast_nonneg T) tbound (show 0≤ε/6 by linarith)
  have powEq : (D^6)^(ε/6)=D^ε := by
    rw [← Real.rpow_natCast_mul d0.le]
    congr 1
    norm_num
    ring
  rw [powEq] at powBound
  exact first.trans ((bound T tz).trans (mul_le_mul_of_nonneg_left powBound kp.le))

/-- The diameter version of the lattice-circle multiplicity estimate, with
no selected base points and no circumradius assumption. -/
theorem real_circle_card_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ (D : ℝ),1≤D → ∀ S : Finset GridPoint,
      (∃ a b r : ℝ,∀ z∈S,EuclideanSemantics.OnRealCircle a b r z) →
      (∀ p∈S,∀ q∈S,((p.x:ℝ)-q.x)^2+((p.y:ℝ)-q.y)^2≤D^2) →
      (S.card:ℝ)≤K*D^ε := by
  classical
  obtain ⟨K,kp,bound⟩ := circle_card_subpower ε hε
  refine ⟨K+2,by linarith,fun D d1 S circle diameter => ?_⟩
  have d0 : 0<D := lt_of_lt_of_le zero_lt_one d1
  have dp : 0≤D^ε := Real.rpow_nonneg d0.le _
  by_cases small : S.card≤2
  · have sc : (S.card:ℝ)≤2 := by exact_mod_cast small
    have one : 1≤D^ε := Real.one_le_rpow d1 hε.le
    calc
      (S.card:ℝ)≤2 := sc
      _ ≤ (K+2)*1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left one (by linarith)
  · obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge small)
    obtain ⟨a,b,rad,hcircle⟩ := circle
    let t : GridPoint → GridPoint := fun z => ⟨z.x-p.x,z.y-p.y⟩
    have ti : Function.Injective t := by
      intro z w eq
      have ex := congrArg GridPoint.x eq
      have ey := congrArg GridPoint.y eq
      have zx : z.x=w.x := sub_left_inj.mp ex
      have zy : z.y=w.y := sub_left_inj.mp ey
      cases z;cases w;cases zx;cases zy;rfl
    have tp : t p=origin := by simp [t,origin]
    have shift (z : GridPoint) (hz : z∈S) :
        EuclideanSemantics.OnRealCircle (a-p.x) (b-p.y) rad (t z) := by
      have h := hcircle z hz
      dsimp [EuclideanSemantics.OnRealCircle,t] at h ⊢
      push_cast
      convert h using 1
      ring
    have cyclic (z : GridPoint) (hz : z∈S) :
        EuclideanSemantics.RealConcyclic origin (t q) (t r) (t z) := by
      refine ⟨a-p.x,b-p.y,rad,?_⟩
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · rw [← tp];exact shift p hp
      · exact shift q hq
      · exact shift r hr
      · exact shift z hz
    have q0 : t q≠origin := by rw [← tp];exact fun eq => pq (ti eq).symm
    have r0 : t r≠origin := by rw [← tp];exact fun eq => pr (ti eq).symm
    have diff : t q≠t r := fun eq => qr (ti eq)
    have noncol := triangleQ_ne_of_realConcyclic (t q) (t r) (t p) (cyclic p hp) q0 r0 diff
    have qd : ((t q).x:ℝ)^2+((t q).y:ℝ)^2≤D^2 := by
      simpa [t] using diameter q hq p hp
    have rd : ((t r).x:ℝ)^2+((t r).y:ℝ)^2≤D^2 := by
      simpa [t] using diameter r hr p hp
    have qrd : (((t q).x:ℝ)-(t r).x)^2+(((t q).y:ℝ)-(t r).y)^2≤D^2 := by
      convert diameter q hq r hr using 1
      dsimp [t]
      push_cast
      ring
    have h := bound D d0 (t q) (t r) noncol qd rd qrd (S.image t) (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact cyclic w hw)
    rw [Finset.card_image_of_injective S ti] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : K≤K+2) dp)

end
end NoFourCircle.Arithmetic
