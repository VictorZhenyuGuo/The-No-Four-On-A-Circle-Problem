import NoFourOnACircleV3_2_ThirdGraph

/-! # A deterministic inventory for every nonprivate third-layer resource -/
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

def isPublic {n r : ℕ} : Resource n r → Bool
  | .line .. | .axis .. => true
  | .privateAxis .. => false

def offsets (n r : ℕ) : Finset ℤ := Finset.Icc (-(4*(r:ℤ)*n)) (4*(r:ℤ)*n)

def publicPool (n r : ℕ) : Finset (Resource n r) :=
  (Finset.univ ×ˢ offsets n r).image (fun (x : Dir r×ℤ)=>.line x.1 x.2) ∪
  (Finset.univ ×ˢ offsets n r).image (fun (x : Dir r×ℤ)=>.axis x.1 x.2)

theorem public_count (n r : ℕ) :
    (publicPool n r).card≤2*(inventory r).length*(8*r*n+1):=by
  have j : (offsets n r).card=8*r*n+1:=by
    unfold offsets;rw [Int.card_Icc]
    rw [show 4*(r:ℤ)*n+1- -(4*(r:ℤ)*n)=((8*r*n+1:ℕ):ℤ) by push_cast;ring]
    exact Int.toNat_natCast _
  apply Finset.card_union_le .. |>.trans
  have f {ι : Type} [DecidableEq ι] (g : Dir r×ℤ→ι) :
      ((Finset.univ ×ˢ offsets n r).image g).card≤(inventory r).length*(8*r*n+1):=by
    apply Finset.card_image_le.trans
    simp [j]
  linarith only [f (fun (x : Dir r×ℤ)=>(Resource.line x.1 x.2 : Resource n r)),f (fun (x : Dir r×ℤ)=>(Resource.axis x.1 x.2 : Resource n r))]

private theorem direction_bound {r} (i : Dir r) : |(direction r i).1|≤(r:ℤ) ∧ |(direction r i).2|≤(r:ℤ):=by
  have v:=(Finset.mem_filter.mp (direction_mem r i)).1
  exact ⟨abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp v).1),abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp v).2)⟩

private theorem coordinate_bound {n} (p : Site n) : |(coordinates p).1|≤(n:ℤ) ∧ |(coordinates p).2|≤(n:ℤ):=by
  let a : Fin n×Fin n:=finProdFinEquiv.symm p
  change |(a.1.val:ℤ)|≤(n:ℤ) ∧ |(a.2.val:ℤ)|≤(n:ℤ)
  rw [abs_of_nonneg (by positivity : (0:ℤ)≤a.1.val),abs_of_nonneg (by positivity : (0:ℤ)≤a.2.val)]
  exact ⟨by exact_mod_cast a.1.isLt.le,by exact_mod_cast a.2.isLt.le⟩

theorem intercept_in_range {n r} (i : Dir r) (p : Site n) : intercept (direction r i) p∈offsets n r:=by
  apply Finset.mem_Icc.mpr;apply abs_le.mp
  obtain ⟨h1,h2⟩:=direction_bound i;obtain ⟨x,y⟩:=coordinate_bound p
  have A:=mul_le_mul h1 y (abs_nonneg _) (Nat.cast_nonneg _)
  have B:=mul_le_mul h2 x (abs_nonneg _) (Nat.cast_nonneg _)
  unfold intercept
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  nlinarith only [A,B,mul_nonneg (Nat.cast_nonneg r : (0:ℤ)≤r) (Nat.cast_nonneg n)]

theorem polar_in_range {n r} (i : Dir r) (p q : Site n) : polar (direction r i) p q∈offsets n r:=by
  apply Finset.mem_Icc.mpr;apply abs_le.mp
  obtain ⟨h1,h2⟩:=direction_bound i;obtain ⟨x,y⟩:=coordinate_bound p;obtain ⟨u,v⟩:=coordinate_bound q
  have one:=(abs_add_le (coordinates p).1 (coordinates q).1).trans (add_le_add x u)
  have two:=(abs_add_le (coordinates p).2 (coordinates q).2).trans (add_le_add y v)
  have A:=mul_le_mul h1 one (abs_nonneg _) (Nat.cast_nonneg _)
  have B:=mul_le_mul h2 two (abs_nonneg _) (Nat.cast_nonneg _)
  unfold polar
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  nlinarith only [A,B]

theorem public_contained {n r} (old : Bool→Finset (Site n)) :
    (pool (r:=r) old).filter (fun z=>isPublic z=true) ⊆ publicPool n r:=by
  intro z hz
  obtain ⟨mem,pub⟩:=Finset.mem_filter.mp hz
  obtain ⟨⟨⟨t,i⟩,p⟩,_,rfl⟩:=Finset.mem_image.mp mem
  cases t with
  | inl a=>exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,_),Finset.mem_product.mpr ⟨Finset.mem_univ _,intercept_in_range i p⟩,rfl⟩)
  | inr tag=>
    change isPublic (axisAt old i p tag)=true at pub
    change axisAt old i p tag∈publicPool n r
    unfold axisAt at pub ⊢
    cases eq : addressAt old (direction r i) p tag with
    | none=>simp [eq,isPublic] at pub
    | some k=>
      have find : address (old tag) (direction r i) p=some k:=by
        unfold addressAt at eq;split at eq;contradiction;exact eq
      obtain ⟨q,_,s⟩:=Option.map_eq_some_iff.mp find
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_product.mpr ⟨Finset.mem_univ _,s ▸ polar_in_range i p q⟩,rfl⟩

/-- A deterministic indexing set permits interchanging expectation and the resource sum
even when the vertices in the realized graph depend on the old random history. -/
theorem public_excess_sum {Ω : Type} {n r : ℕ} (atoms : Finset Ω) (mass : Ω→ℚ)
    (old : Ω→Bool→Finset (Site n)) (loss : Ω→Resource n r→ℚ)
    (nonneg : ∀o∈atoms,0≤mass o) (ln : ∀o z,0≤loss o z)
    (privateZero : ∀o∈atoms,∀d t p,loss o (.privateAxis d t p)=0)
    (bound : ℚ) (bn : 0≤bound)
    (per : ∀z∈publicPool n r,(∑o∈atoms,mass o*loss o z)≤bound) :
    (∑o∈atoms,mass o*∑z∈pool (old o),loss o z)≤
      (2*(inventory r).length*(8*r*n+1):ℕ)*bound:=by
  have each (o) (ho : o∈atoms) : (∑z∈pool (old o),loss o z)≤∑z∈publicPool n r,loss o z:=by
    have eq : (∑z∈(pool (old o)).filter (fun z=>isPublic z=true),loss o z)=∑z∈pool (old o),loss o z:=by
      rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro z _;cases z <;> simp [isPublic,privateZero o ho]
    rw [←eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (public_contained (old o)) (fun z _ _=>ln o z)
  apply (Finset.sum_le_sum (fun o ho=>mul_le_mul_of_nonneg_left (each o ho) (nonneg o ho))).trans
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum per).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast public_count n r) bn

end
end NoFourCircle.ThirdGraph
