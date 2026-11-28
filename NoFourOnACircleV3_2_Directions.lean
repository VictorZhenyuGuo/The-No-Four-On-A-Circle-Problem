import NoFourOnACircleV3_2_LineCapacity
namespace NoFourCircle.FirstDirections
open FirstLineGraph
noncomputable section
open scoped BigOperators

abbrev ZPoint := ℤ×ℤ
def box (r : ℕ) : Finset ZPoint :=
  (Finset.Icc (-(r:ℤ)) (r:ℤ)) ×ˢ (Finset.Icc (-(r:ℤ)) (r:ℤ))
def forward (d : ZPoint) := 0<d.1 ∨ (d.1=0 ∧ 0<d.2)
instance (d : ZPoint) : Decidable (forward d) := by unfold forward; infer_instance
def heavy (r : ℕ) : Finset ZPoint := (box r).filter fun d=>forward d ∧ Int.gcd d.1 d.2=1

theorem mem_box (r : ℕ) (d : ZPoint) : d∈box r ↔ height d≤r := by
  simp only [box,Finset.mem_product,Finset.mem_Icc,height,max_le_iff]
  have f (z : ℤ) : -(r:ℤ)≤z ∧ z≤r ↔ z.natAbs≤r := by
    rw [←abs_le,←Int.natCast_natAbs]
    exact_mod_cast Iff.rfl
  rw [f,f]

theorem count_box (r : ℕ) : (box r).card=(2*r+1)^2 := by
  simp only [box,Finset.card_product,Int.card_Icc]
  have L : ((r:ℤ)+1-(-(r:ℤ))).toNat=2*r+1 := by omega
  rw [L,pow_two]

theorem count_shell (r h : ℕ) (hp : 0<h) :
    ((heavy r).filter (fun d=>height d=h)).card≤8*h := by
  have inc : box (h-1)⊆box h := by intro d hd; rw [mem_box] at hd ⊢; omega
  have inc' : (heavy r).filter (fun d=>height d=h)⊆box h \ box (h-1) := by
    intro d hd
    have ht := (Finset.mem_filter.mp hd).2
    simp only [Finset.mem_sdiff,mem_box,ht,le_refl,true_and]
    omega
  apply (Finset.card_le_card inc').trans
  rw [Finset.card_sdiff_of_subset inc,count_box,count_box]
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [Nat.add_one_sub_one]
  apply Nat.sub_le_of_le_add
  nlinarith

private theorem height_pos {r : ℕ} {d : ZPoint} (h : d∈heavy r) : 0<height d := by
  obtain ⟨_,dir,_⟩ := Finset.mem_filter.mp h
  by_contra! he
  have x : d.1=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at he; omega)
  have y : d.2=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at he; omega)
  simp [forward,x,y] at dir

theorem nonparallel {r : ℕ} {d f : ZPoint} (hd : d∈heavy r) (hf : f∈heavy r) (diff : d≠f) :
    d.1*f.2 ≠ d.2*f.1 := by
  intro par
  obtain ⟨_,od,gd⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,of',gf⟩ := Finset.mem_filter.mp hf
  obtain ⟨u,v,bez⟩ := LightTrapezoid.coprime_bezout gd
  obtain ⟨a,b,bez'⟩ := LightTrapezoid.coprime_bezout gf
  let t := u*f.1+v*f.2
  have ex : f.1=d.1*t := by dsimp [t]; linear_combination -f.1*bez-v*par
  have ey : f.2=d.2*t := by dsimp [t]; linear_combination -f.2*bez+u*par
  have dvd : t∣(1:ℤ) := ⟨a*d.1+b*d.2,by rw [←bez',ex,ey]; ring⟩
  have absOne := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr dvd)
  rcases Int.natAbs_eq t with y|y
  · have one : t=1 := by omega
    apply diff
    exact Prod.ext (by simpa [one] using ex.symm) (by simpa [one] using ey.symm)
  · have neg : t= -1 := by omega
    rw [neg,mul_neg_one] at ex ey
    unfold forward at od of'
    omega

def lineCap (d : ZPoint) : ℝ := min 1 (4/(height d:ℝ))
theorem heavy_rank (r : ℕ) (rp : 1≤r) : (heavy r).card≤100*r^2 := by
  apply (Finset.card_le_card (Finset.filter_subset ..)).trans
  rw [count_box]; nlinarith
theorem count_strong (r : ℕ) : ((heavy r).filter (fun d=>¬2*lineCap d≤1)).card≤336 := by
  have sub : (heavy r).filter (fun d=>¬2*lineCap d≤1)⊆box 7 := by
    intro d hd
    rw [mem_box]
    obtain ⟨inc,big⟩ := Finset.mem_filter.mp hd
    have pos : (0:ℝ)<height d := by exact_mod_cast height_pos inc
    have v := min_le_right (1:ℝ) (4/(height d:ℝ))
    change ¬2*min 1 (4/(height d:ℝ))≤1 at big
    by_contra! bad
    have e : (8:ℝ)≤height d := by exact_mod_cast (show 8≤height d by omega)
    have q : 4/(height d:ℝ)≤1/2 := (div_le_iff₀ pos).2 (by linarith)
    linarith
  exact (Finset.card_le_card sub).trans (by rw [count_box]; decide)

theorem mass_all (r : ℕ) : ∑d∈heavy r,lineCap d≤32*r := by
  have into : ∀d∈heavy r,height d∈Finset.Icc 1 r := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨height_pos hd,(mem_box r d).mp (Finset.mem_filter.mp hd).1⟩
  rw [←Finset.sum_fiberwise_of_maps_to into lineCap]
  calc
    _ ≤ ∑h∈Finset.Icc 1 r, (32:ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have pos : (0:ℝ)<h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
      calc
        _ ≤ ∑ _d ∈ (heavy r).filter (fun d=>height d=h), 4/(h:ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          simp only [lineCap,(Finset.mem_filter.mp hd).2,min_le_right]
        _ = (((heavy r).filter (fun d=>height d=h)).card:ℝ)*(4/h) := by simp
        _ ≤ (8*(h:ℝ))*(4/h) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast count_shell r h (Finset.mem_Icc.mp hh).1
        _ = 32 := by field_simp; ring
    _ = 32*r := by simp [Nat.card_Icc,mul_comm]

end
end NoFourCircle.FirstDirections
