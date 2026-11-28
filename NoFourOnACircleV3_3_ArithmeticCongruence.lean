import NoFourOnACircleV3_3_ArithmeticLattice

/-! # Determinants and residue classes of primitive Gaussian pairs -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

abbrev GaussianPair := GaussianInt×GaussianInt

def gaussianDet (u v : GaussianPair) : GaussianInt := u.1*v.2-u.2*v.1

theorem gaussianNorm_sub_le (x y : GaussianInt) :
    gaussianNorm (x-y)≤2*(gaussianNorm x+gaussianNorm y) := by
  apply Int.ofNat_le.mp
  change ((x-y).norm.natAbs:ℤ)≤(2:ℤ)*((x.norm.natAbs:ℤ)+(y.norm.natAbs:ℤ))
  simp only [GaussianInt.abs_natCast_norm]
  simp only [Zsqrtd.norm,Zsqrtd.re_sub,Zsqrtd.im_sub]
  nlinarith [sq_nonneg (x.re+y.re),sq_nonneg (x.im+y.im)]

theorem gaussianDet_norm_le (u v : GaussianPair) (X Y : ℕ)
    (ux : gaussianNorm u.1≤X) (uy : gaussianNorm u.2≤Y)
    (vx : gaussianNorm v.1≤X) (vy : gaussianNorm v.2≤Y) :
    gaussianNorm (gaussianDet u v)≤4*X*Y := by
  have h := gaussianNorm_sub_le (u.1*v.2) (u.2*v.1)
  simp only [map_mul] at h
  have a := Nat.mul_le_mul ux vy
  have b := Nat.mul_le_mul uy vx
  dsimp [gaussianDet]
  nlinarith

/-- Equal residues provide an integral linear combination of the chosen
primitive pair and the second basis vector. -/
theorem gaussian_same_residue_decomposition (u v x y : GaussianPair)
    (primitive : IsCoprime u.1 u.2) (m : GaussianInt) (hm : m≠0)
    (dv : m∣gaussianDet u v) (dx : m∣gaussianDet u x) (dy : m∣gaussianDet u y)
    (same : (gaussianDet u x/m)%(gaussianDet u v/m)=
      (gaussianDet u y/m)%(gaussianDet u v/m)) :
    ∃ c d : GaussianInt,
      x.1=y.1+c*u.1+d*v.1 ∧ x.2=y.2+c*u.2+d*v.2 := by
  let δ := gaussianDet u v/m
  let a := gaussianDet u x/m
  let b := gaussianDet u y/m
  let d := a/δ-b/δ
  have eq : a-b=δ*d := by
    change a%δ=b%δ at same
    rw [EuclideanDomain.mod_eq_sub_mul_div,EuclideanDomain.mod_eq_sub_mul_div] at same
    dsimp [d]
    linear_combination same
  have mmv : m*δ=gaussianDet u v := EuclideanDomain.mul_div_cancel' hm dv
  have mmx : m*a=gaussianDet u x := EuclideanDomain.mul_div_cancel' hm dx
  have mmy : m*b=gaussianDet u y := EuclideanDomain.mul_div_cancel' hm dy
  have detEq : gaussianDet u x-gaussianDet u y=(gaussianDet u v)*d := by
    rw [← mmx,← mmy,← mmv]
    linear_combination m*eq
  have parallel : u.1*(x.2-y.2-d*v.2)=u.2*(x.1-y.1-d*v.1) := by
    dsimp [gaussianDet] at detEq
    linear_combination detEq
  obtain ⟨c,cx,cy⟩ := primitive_parallel_multiple u.1 u.2
    (x.1-y.1-d*v.1) (x.2-y.2-d*v.2) primitive parallel
  refine ⟨c,d,?_,?_⟩
  · linear_combination cx
  · linear_combination cy

/-- Maximal determinant bounds the two coefficients in each residue fibre. -/
theorem gaussian_same_residue_bounded (u v x y : GaussianPair)
    (primitive : IsCoprime u.1 u.2) (m : GaussianInt) (hm : m≠0)
    (nz : gaussianDet u v≠0)
    (dv : m∣gaussianDet u v) (dx : m∣gaussianDet u x) (dy : m∣gaussianDet u y)
    (same : (gaussianDet u x/m)%(gaussianDet u v/m)=
      (gaussianDet u y/m)%(gaussianDet u v/m))
    (ux : gaussianNorm (gaussianDet u x)≤gaussianNorm (gaussianDet u v))
    (uy : gaussianNorm (gaussianDet u y)≤gaussianNorm (gaussianDet u v))
    (xv : gaussianNorm (gaussianDet x v)≤gaussianNorm (gaussianDet u v))
    (yv : gaussianNorm (gaussianDet y v)≤gaussianNorm (gaussianDet u v)) :
    ∃ c∈gaussianDisc 4,∃ d∈gaussianDisc 4,
      x.1=y.1+c*u.1+d*v.1 ∧ x.2=y.2+c*u.2+d*v.2 := by
  obtain ⟨c,d,ex,ey⟩ := gaussian_same_residue_decomposition u v x y primitive m hm dv dx dy same
  have ce : c*gaussianDet u v=gaussianDet x v-gaussianDet y v := by
    dsimp [gaussianDet]
    linear_combination -v.2*ex+v.1*ey
  have de : gaussianDet u v*d=gaussianDet u x-gaussianDet u y := by
    dsimp [gaussianDet]
    linear_combination -u.1*ey+u.2*ex
  have np : 0<gaussianNorm (gaussianDet u v) :=
    Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr nz)
  have cb : gaussianNorm c≤4 := by
    have h := gaussianNorm_sub_le (gaussianDet x v) (gaussianDet y v)
    rw [← ce,map_mul] at h
    have mul : gaussianNorm c*gaussianNorm (gaussianDet u v)≤4*gaussianNorm (gaussianDet u v) := by omega
    exact Nat.le_of_mul_le_mul_right mul np
  have db : gaussianNorm d≤4 := by
    have h := gaussianNorm_sub_le (gaussianDet u x) (gaussianDet u y)
    rw [← de,map_mul] at h
    have mul : gaussianNorm (gaussianDet u v)*gaussianNorm d≤gaussianNorm (gaussianDet u v)*4 := by omega
    exact Nat.le_of_mul_le_mul_left mul np
  exact ⟨c,(mem_gaussianDisc c 4).mpr cb,d,(mem_gaussianDisc d 4).mpr db,ex,ey⟩

/-- Counting residue classes and their uniformly bounded fibres gives the
uniform lattice bound without a volume or triangulation argument. -/
theorem gaussian_max_det_card_bound (S : Finset GaussianPair) (u v : GaussianPair)
    (hu : u∈S) (hv : v∈S) (primitive : IsCoprime u.1 u.2)
    (nz : gaussianDet u v≠0)
    (maximal : ∀ x∈S,∀ y∈S,gaussianNorm (gaussianDet x y)≤gaussianNorm (gaussianDet u v))
    (m : GaussianInt) (hm : m≠0) (divs : ∀ x∈S,m∣gaussianDet u x) :
    S.card*gaussianNorm m≤11664*gaussianNorm (gaussianDet u v) := by
  classical
  let δ := gaussianDet u v/m
  let code : GaussianPair → GaussianInt := fun w => (gaussianDet u w/m)%δ
  have dv : m∣gaussianDet u v := divs v hv
  have mm : m*δ=gaussianDet u v := EuclideanDomain.mul_div_cancel' hm dv
  have δz : δ≠0 := by intro h;rw [h,mul_zero] at mm;exact nz mm.symm
  have fibre (r : GaussianInt) : (S.filter (fun x => code x=r)).card≤1296 := by
    by_cases ne : (S.filter (fun x => code x=r)).Nonempty
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨ys,yr⟩ := Finset.mem_filter.mp hy
      let f : GaussianInt×GaussianInt → GaussianPair :=
        fun cd => (y.1+cd.1*u.1+cd.2*v.1,y.2+cd.1*u.2+cd.2*v.2)
      have sub : S.filter (fun x => code x=r)⊆
          ((gaussianDisc 4)×ˢ(gaussianDisc 4)).image f := by
        intro x hx
        obtain ⟨xs,xr⟩ := Finset.mem_filter.mp hx
        obtain ⟨c,hc,d,hd,ex,ey⟩ := gaussian_same_residue_bounded u v x y primitive m hm nz dv
          (divs x xs) (divs y ys) (xr.trans yr.symm)
          (maximal u hu x xs) (maximal u hu y ys) (maximal x xs v hv) (maximal y ys v hv)
        exact Finset.mem_image.mpr ⟨(c,d),Finset.mem_product.mpr ⟨hc,hd⟩,Prod.ext ex.symm ey.symm⟩
      have card : (gaussianDisc 4).card≤36 := by simpa using gaussianDisc_card_le 4 (by decide)
      calc
        _ ≤ (((gaussianDisc 4)×ˢ(gaussianDisc 4)).image f).card := Finset.card_le_card sub
        _ ≤ ((gaussianDisc 4)×ˢ(gaussianDisc 4)).card := Finset.card_image_le
        _ = (gaussianDisc 4).card*(gaussianDisc 4).card := Finset.card_product _ _
        _ ≤ 36*36 := Nat.mul_le_mul card card
        _ = _ := by norm_num
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have cover : S.card≤1296*(S.image code).card :=
    Finset.card_le_mul_card_image S 1296 (fun r _ => fibre r)
  have rem : (S.image code).card≤9*gaussianNorm δ := by
    have h := gaussian_remainder_image_card_le δ δz (S.image (fun w => gaussianDet u w/m))
    simpa only [Finset.image_image] using h
  have norms : gaussianNorm m*gaussianNorm δ=gaussianNorm (gaussianDet u v) := by
    rw [← map_mul,mm]
  calc
    S.card*gaussianNorm m≤(1296*(9*gaussianNorm δ))*gaussianNorm m :=
      Nat.mul_le_mul_right _ (cover.trans (Nat.mul_le_mul_left _ rem))
    _ = 11664*gaussianNorm (gaussianDet u v) := by rw [← norms];ring

/-- Uniform count of primitive Gaussian pairs whose pairwise determinants
are divisible by one modulus, including the rank-one exception. -/
theorem primitive_gaussian_pair_count (S : Finset GaussianPair)
    (primitive : ∀ w∈S,IsCoprime w.1 w.2)
    (m : GaussianInt) (hm : m≠0)
    (divs : ∀ u∈S,∀ v∈S,m∣gaussianDet u v)
    (X Y : ℕ) (bounds : ∀ w∈S,gaussianNorm w.1≤X ∧ gaussianNorm w.2≤Y) :
    S.card*gaussianNorm m≤4*gaussianNorm m+46656*X*Y := by
  classical
  by_cases zero : ∀ u∈S,∀ v∈S,gaussianDet u v=0
  · have card := primitive_parallel_card_le_four S primitive (by
      intro u hu v hv
      exact sub_eq_zero.mp (zero u hu v hv))
    exact (Nat.mul_le_mul_right _ card).trans (Nat.le_add_right _ _)
  · push_neg at zero
    obtain ⟨x,hx,y,hy,nxy⟩ := zero
    obtain ⟨⟨u,v⟩,uv,maximal⟩ := Finset.exists_max_image (S×ˢS)
      (fun w => gaussianNorm (gaussianDet w.1 w.2))
      ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩⟩
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp uv
    have nz : gaussianDet u v≠0 := by
      intro eq
      have h := maximal (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
      change gaussianNorm (gaussianDet x y)≤gaussianNorm (gaussianDet u v) at h
      rw [eq,gaussianNorm_zero] at h
      exact nxy ((gaussianNorm_eq_zero _).mp (Nat.eq_zero_of_le_zero h))
    have count := gaussian_max_det_card_bound S u v hu hv (primitive u hu) nz
      (fun a ha b hb => maximal (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)) m hm (divs u hu)
    have norm := gaussianDet_norm_le u v X Y (bounds u hu).1 (bounds u hu).2
      (bounds v hv).1 (bounds v hv).2
    nlinarith

/-- A coprime linear congruence forces divisibility of all determinants. -/
theorem determinant_dvd_of_congruence (a b m : GaussianInt) (cop : IsCoprime a m)
    (u v : GaussianPair) (hu : m∣a*u.1+b*u.2) (hv : m∣a*v.1+b*v.2) :
    m∣gaussianDet u v := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  obtain ⟨c,d,bez⟩ := cop
  refine ⟨c*(r*v.2-s*u.2)+d*gaussianDet u v,?_⟩
  dsimp [gaussianDet]
  linear_combination -(u.1*v.2-u.2*v.1)*bez+c*v.2*hr-c*u.2*hs

/-- The primitive-pair congruence count used in the large-common-factor
triangle estimate. `X` and `Y` are squared norm bounds. -/
theorem primitive_gaussian_congruence_count (S : Finset GaussianPair)
    (primitive : ∀ w∈S,IsCoprime w.1 w.2)
    (a b m : GaussianInt) (hm : m≠0) (cop : IsCoprime a m)
    (congruence : ∀ w∈S,m∣a*w.1+b*w.2)
    (X Y : ℕ) (bounds : ∀ w∈S,gaussianNorm w.1≤X ∧ gaussianNorm w.2≤Y) :
    S.card*gaussianNorm m≤4*gaussianNorm m+46656*X*Y :=
  primitive_gaussian_pair_count S primitive m hm
    (fun u hu v hv => determinant_dvd_of_congruence a b m cop u v
      (congruence u hu) (congruence v hv)) X Y bounds

end
end NoFourCircle.Arithmetic
