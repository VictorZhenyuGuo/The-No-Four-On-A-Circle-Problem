import NoFourOnACircleV3_3_ArithmeticTriangleCount

/-! # Explicit normalization data for noncollinear integer triangles -/
namespace NoFourCircle.Arithmetic
noncomputable section

structure TriangleData (p q : GaussianInt) where
  δ : GaussianInt
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ
  u : GaussianInt
  v : GaussianInt
  δ_ne : δ≠0
  c₁_pos : 0<c₁
  c₂_pos : 0<c₂
  c₃_pos : 0<c₃
  left_eq : p=δ*(c₁:GaussianInt)*u
  third_eq : q-p=δ*(c₃:GaussianInt)*v
  primitive : IsCoprime u v
  left_coprime : IsCoprime (c₁:GaussianInt) (c₂:GaussianInt)
  right_coprime : IsCoprime (c₃:GaussianInt) (c₂:GaussianInt)
  congruence : (c₂:GaussianInt)∣(c₁:GaussianInt)*u+(c₃:GaussianInt)*v
  area_ne : gaussianArea u v≠0
  common_dvd : gaussianTriangleCommon p q∣8*c₁*c₂*c₃*gaussianContent δ*gaussianNorm δ

theorem gaussianArea_scaled (δ u v : GaussianInt) (a c : ℕ) :
    gaussianArea (δ*(a:GaussianInt)*u) (δ*(c:GaussianInt)*v)=
      δ.norm*(a:ℤ)*(c:ℤ)*gaussianArea u v := by
  rw [mul_assoc,mul_assoc,gaussianArea_mul_left]
  simp [gaussianArea]
  ring

theorem gaussianArea_right_sub_self (p q : GaussianInt) : gaussianArea p (q-p)=gaussianArea p q := by
  simp [gaussianArea]
  ring

/-- Every genuine integer triangle has the normalization data used by the
primitive-pair counting estimate. -/
theorem nonempty_triangleData (p q : GaussianInt) (area : gaussianArea p q≠0) :
    Nonempty (TriangleData p q) := by
  have pn : p≠0 := by intro eq;subst p;exact area (by simp [gaussianArea])
  have qn : q≠0 := by intro eq;subst q;exact area (by simp [gaussianArea])
  obtain ⟨δ,a,b,dn,pa,qb,cop⟩ := exists_primitive_gaussian_factors p q pn
  have an : a≠0 := by intro eq;rw [eq,mul_zero] at pa;exact pn pa
  have bn : b≠0 := by intro eq;rw [eq,mul_zero] at qb;exact qn qb
  have cn : b-a≠0 := by
    intro eq
    have ab := sub_eq_zero.mp eq
    have qp : q=p := by rw [qb,pa,ab]
    exact area (by rw [qp];simp [gaussianArea])
  obtain ⟨u,_,au⟩ := exists_primitive_integer_factor a an
  obtain ⟨w,_,bw⟩ := exists_primitive_integer_factor b bn
  obtain ⟨v,_,cv⟩ := exists_primitive_integer_factor (b-a) cn
  have ac : IsCoprime a (b-a) := by
    obtain ⟨s,t,h⟩ := cop
    refine ⟨s+t,t,?_⟩
    linear_combination h
  have cb : IsCoprime (b-a) b := by
    obtain ⟨s,t,h⟩ := cop
    refine ⟨-s,s+t,?_⟩
    linear_combination h
  have ua : u∣a := ⟨gaussianContent a,by linear_combination au⟩
  have vc : v∣b-a := ⟨gaussianContent (b-a),by linear_combination cv⟩
  have primitive : IsCoprime u v :=
    (ac.of_isCoprime_of_dvd_left ua).of_isCoprime_of_dvd_right vc
  have left : p=δ*(gaussianContent a:GaussianInt)*u := by linear_combination pa+δ*au
  have third : q-p=δ*(gaussianContent (b-a):GaussianInt)*v := by
    linear_combination qb-pa+δ*cv
  have noncollinear : gaussianArea u v≠0 := by
    intro eq
    have scale := gaussianArea_scaled δ u v (gaussianContent a) (gaussianContent (b-a))
    rw [← left,← third,gaussianArea_right_sub_self,eq,mul_zero] at scale
    exact area scale
  refine ⟨{
    δ := δ,c₁ := gaussianContent a,c₂ := gaussianContent b,c₃ := gaussianContent (b-a),u := u,v := v
    δ_ne := dn,c₁_pos := gaussianContent_pos a an,c₂_pos := gaussianContent_pos b bn,
    c₃_pos := gaussianContent_pos (b-a) cn,left_eq := left,third_eq := third,
    primitive := primitive,left_coprime := gaussianContent_coprime a b cop,
    right_coprime := gaussianContent_coprime (b-a) b cb,
    congruence := ⟨w,by linear_combination -au-cv+bw⟩,
    area_ne := noncollinear,common_dvd := ?_ }⟩
  rw [pa,qb]
  exact gaussianTriangleCommon_dvd δ a b cop

/-- A fixed choice of Gaussian gcd and integer contents for each triangle. -/
def triangleData (p q : GaussianInt) (area : gaussianArea p q≠0) : TriangleData p q :=
  Classical.choice (nonempty_triangleData p q area)

structure TriangleKey where
  δ : GaussianInt
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ
  deriving DecidableEq

def TriangleData.key {p q : GaussianInt} (d : TriangleData p q) : TriangleKey :=
  ⟨d.δ,d.c₁,d.c₂,d.c₃⟩

def TriangleKey.weight (k : TriangleKey) : ℕ :=
  (k.c₁*k.c₂*k.c₃)^2*(gaussianNorm k.δ)^2

theorem TriangleData.key_weight_pos {p q : GaussianInt} (d : TriangleData p q) :
    0<d.key.weight := by
  have np : 0<gaussianNorm d.δ := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr d.δ_ne)
  dsimp [TriangleData.key,TriangleKey.weight]
  exact Nat.mul_pos (pow_pos (Nat.mul_pos (Nat.mul_pos d.c₁_pos d.c₂_pos) d.c₃_pos) _) (pow_pos np _)

/-- Within a parameter fibre the two primitive sides determine the original
triangle uniquely. -/
theorem TriangleData.reconstruction {p q p' q' : GaussianInt} (d : TriangleData p q)
    (d' : TriangleData p' q') (key : d.key=d'.key) (u : d.u=d'.u) (v : d.v=d'.v) :
    p=p' ∧ q=q' := by
  have de := congrArg TriangleKey.δ key
  have c₁ := congrArg TriangleKey.c₁ key
  have c₃ := congrArg TriangleKey.c₃ key
  change d.δ=d'.δ at de
  change d.c₁=d'.c₁ at c₁
  change d.c₃=d'.c₃ at c₃
  have pe : p=p' := by rw [d.left_eq,d'.left_eq,de,c₁,u]
  refine ⟨pe,?_⟩
  have e := d.third_eq
  rw [de,c₃,v,← d'.third_eq,pe] at e
  exact sub_left_inj.mp e

theorem TriangleData.norm_bounds {p q : GaussianInt} (d : TriangleData p q) (R : ℕ)
    (pbound : gaussianNorm p≤R^2) (qbound : gaussianNorm (q-p)≤R^2) :
    (d.c₁^2*gaussianNorm d.δ)*gaussianNorm d.u≤R^2 ∧
    (d.c₃^2*gaussianNorm d.δ)*gaussianNorm d.v≤R^2 := by
  have normNat (c : ℕ) : gaussianNorm (c:GaussianInt)=c^2 := by
    simp [gaussianNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two]
  rw [d.left_eq,map_mul,map_mul,normNat] at pbound
  rw [d.third_eq,map_mul,map_mul,normNat] at qbound
  constructor
  · nlinarith only [pbound]
  · nlinarith only [qbound]

end
end NoFourCircle.Arithmetic
