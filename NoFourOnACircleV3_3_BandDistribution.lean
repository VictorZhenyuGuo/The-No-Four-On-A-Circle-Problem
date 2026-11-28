import NoFourOnACircleV3_3_HostThirdNoWrap

/-! Literal uniform and two-uniform displacement distributions used in the
host no-wrap argument, including the symmetry and superlevel interval claim. -/
namespace NoFourCircle.BandDistribution
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def band (l : ℕ) : Finset ℤ := Icc (-(l:ℤ)) (l:ℤ)
def sumFiber (l : ℕ) (x : ℤ) : Finset (ℤ×ℤ) :=
  (band l ×ˢ band l).filter (fun ab=>ab.1+ab.2=x)

theorem band_card (l : ℕ) : (band l).card=2*l+1 := by
  simp [band,Int.card_Icc]
  omega

theorem displacement_support (l : ℕ) : (HostThird.displacements l).toFinset=band l := by
  ext x
  simp only [HostThird.displacements,List.mem_toFinset,List.mem_map,List.mem_range,
    band,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨lo,hi⟩
    refine ⟨(x+(l:ℤ)).toNat,?_,?_⟩ <;> omega

theorem displacements_nodup (l : ℕ) : (HostThird.displacements l).Nodup := by
  unfold HostThird.displacements
  apply List.Nodup.map _ List.nodup_range
  intro a b equal
  change (a:ℤ)-l=(b:ℤ)-l at equal
  omega

theorem independent_sample_space_card (l : ℕ) :
    (band l ×ˢ band l).card=(2*l+1)^2 := by rw [Finset.card_product,band_card]; ring

private theorem fiber_interval (l : ℕ) (x : ℤ) :
    (sumFiber l x).card=(Icc (max (-(l:ℤ)) (x-l)) (min (l:ℤ) (x+l))).card := by
  apply Finset.card_bij (fun ab _=>ab.1)
  · intro ab hab
    simp only [sumFiber,Finset.mem_filter,Finset.mem_product,band,Finset.mem_Icc] at hab
    simp only [Finset.mem_Icc,le_min_iff,max_le_iff]
    omega
  · intro a ha b hb eq
    simp only [sumFiber,Finset.mem_filter] at ha hb
    apply Prod.ext eq
    omega
  · intro a ha
    simp only [Finset.mem_Icc,le_min_iff,max_le_iff] at ha
    refine ⟨(a,x-a),?_,rfl⟩
    simp only [sumFiber,Finset.mem_filter,Finset.mem_product,band,Finset.mem_Icc]
    omega

/-- The exact triangular number of pairs of independent uniform displacements. -/
theorem sum_fiber_card (l : ℕ) (x : ℤ) :
    (sumFiber l x).card=(2*(l:ℤ)+1-|x|).toNat := by
  rw [fiber_interval,Int.card_Icc]
  by_cases xp : 0≤x
  · rw [abs_of_nonneg xp]
    simp only [min_def,max_def]
    split <;> split <;> omega
  · rw [abs_of_neg (lt_of_not_ge xp)]
    simp only [min_def,max_def]
    split <;> split <;> omega

def uniformMass (l : ℕ) (x : ℤ) : ℝ :=
  if x∈band l then 1/(2*(l:ℝ)+1) else 0

def pairMass (l : ℕ) (x : ℤ) : ℝ :=
  ((sumFiber l x).card:ℝ)/(2*(l:ℝ)+1)^2

theorem uniform_mass_formula (l : ℕ) (x : ℤ) :
    uniformMass l x=if |x|≤(l:ℤ) then 1/(2*(l:ℝ)+1) else 0 := by
  simp only [uniformMass,band,Finset.mem_Icc,abs_le]

theorem pair_mass_formula (l : ℕ) (x : ℤ) :
    pairMass l x=max 0 (2*(l:ℝ)+1-|((x:ℤ):ℝ)|)/(2*(l:ℝ)+1)^2 := by
  rw [pairMass,sum_fiber_card]
  congr 1
  by_cases nonnegative : 0≤2*(l:ℤ)+1-|x|
  · have cast : (0:ℝ)≤2*(l:ℝ)+1-|((x:ℤ):ℝ)| := by exact_mod_cast nonnegative
    rw [max_eq_right cast,←Int.cast_natCast,Int.toNat_of_nonneg nonnegative]
    push_cast
    rfl
  · have cast : 2*(l:ℝ)+1-|((x:ℤ):ℝ)|≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge nonnegative))
    rw [Int.toNat_eq_zero.mpr (le_of_lt (lt_of_not_ge nonnegative)),Nat.cast_zero,max_eq_left cast]

theorem uniform_symmetric (l : ℕ) (x : ℤ) : uniformMass l (-x)=uniformMass l x := by
  simp only [uniform_mass_formula,abs_neg]

theorem pair_symmetric (l : ℕ) (x : ℤ) : pairMass l (-x)=pairMass l x := by
  simp only [pair_mass_formula,Int.cast_neg,abs_neg]

theorem uniform_radial_antitone (l : ℕ) {x y : ℤ} (h : |x|≤|y|) :
    uniformMass l y≤uniformMass l x := by
  simp only [uniform_mass_formula]
  split <;> split <;> try positivity
  · exact le_rfl
  · omega

theorem pair_radial_antitone (l : ℕ) {x y : ℤ} (h : |x|≤|y|) :
    pairMass l y≤pairMass l x := by
  rw [pair_mass_formula,pair_mass_formula]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply max_le_max le_rfl
  have cast : |((x:ℤ):ℝ)|≤|((y:ℤ):ℝ)| := by exact_mod_cast h
  linarith only [cast]

theorem uniform_maximum (l : ℕ) (x : ℤ) :
    uniformMass l x≤1/(2*(l:ℝ)+1) ∧ uniformMass l 0=1/(2*(l:ℝ)+1) := by
  simp only [uniform_mass_formula,abs_zero]
  constructor
  · split
    · exact le_rfl
    · positivity
  · simp

theorem pair_maximum (l : ℕ) (x : ℤ) :
    pairMass l x≤1/(2*(l:ℝ)+1) ∧ pairMass l 0=1/(2*(l:ℝ)+1) := by
  have zero : pairMass l 0=1/(2*(l:ℝ)+1) := by
    rw [pair_mass_formula]
    norm_num only [Int.cast_zero,abs_zero,sub_zero]
    rw [max_eq_right (by positivity : (0:ℝ)≤2*l+1)]
    field_simp
  refine ⟨?_,zero⟩
  rw [←zero]
  exact pair_radial_antitone l (by simp)

private theorem middle_abs {x z y : ℤ} (xz : x≤z) (zy : z≤y) :
    |z|≤|x| ∨ |z|≤|y| := by
  by_cases zp : 0≤z
  · right
    rw [abs_of_nonneg zp,abs_of_nonneg (zp.trans zy)]
    exact zy
  · left
    have zn : z<0 := lt_of_not_ge zp
    rw [abs_of_neg zn,abs_of_neg (xz.trans_lt zn)]
    omega

/-- Integer superlevel sets are intervals (possibly empty). -/
theorem uniform_superlevel_interval (l : ℕ) (t : ℝ) {x z y : ℤ}
    (xz : x≤z) (zy : z≤y) (left : t≤uniformMass l x) (right : t≤uniformMass l y) :
    t≤uniformMass l z := by
  rcases middle_abs xz zy with h|h
  · exact left.trans (uniform_radial_antitone l h)
  · exact right.trans (uniform_radial_antitone l h)

theorem pair_superlevel_interval (l : ℕ) (t : ℝ) {x z y : ℤ}
    (xz : x≤z) (zy : z≤y) (left : t≤pairMass l x) (right : t≤pairMass l y) :
    t≤pairMass l z := by
  rcases middle_abs xz zy with h|h
  · exact left.trans (pair_radial_antitone l h)
  · exact right.trans (pair_radial_antitone l h)

end
end NoFourCircle.BandDistribution
