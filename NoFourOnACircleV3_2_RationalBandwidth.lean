import NoFourOnACircleV3_2_KernelSlice
/-! # Rational implementation of a real cyclic bandwidth
All actual kernel values depend only on the finitely many half-bandwidths.
For a specified real H the rational sampler can realize every one of them
exactly, while preserving H to any prescribed positive tolerance. -/
namespace NoFourCircle.BandwidthImplementation
open CyclicProjection

theorem rational_bandwidth (n : ℕ) {H tol : ℝ} (hp : 2<H) (tp : 0<tol) :
    ∃ h : ℚ, 2<h ∧ (h:ℝ)≤H ∧ H-tol<(h:ℝ) ∧
      ∀ k≤n,halfBand k h=⌊(k:ℝ)/H⌋₊ := by
  let threshold (k : ℕ):ℝ:=(k:ℝ)/((⌊(k:ℝ)/H⌋₊:ℝ)+1)
  have h0 : 0<H := by linarith
  have below (k : ℕ) : threshold k<H := by
    have p : 0<((⌊(k:ℝ)/H⌋₊:ℝ)+1) := by positivity
    apply (div_lt_iff₀ p).mpr
    have top := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one ((k:ℝ)/H))
    linarith only [top]
  have bnd : ∀ s : Finset ℕ,∃ x : ℝ,x<H ∧ 2≤x ∧ H-tol≤x ∧ ∀k∈s,threshold k≤x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨max 2 (H-tol),max_lt hp (by linarith),le_max_left ..,le_max_right ..,by simp⟩
    | insert a S _ ih =>
      obtain ⟨y,b,c,d,e⟩:=ih
      refine ⟨max y (threshold a),max_lt b (below a),c.trans (le_max_left ..),d.trans (le_max_left ..),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|w
      · exact le_max_right .. 
      · exact (e k w).trans (le_max_left ..)
  obtain ⟨x,xh,xp,xt,xk⟩:=bnd (Finset.range (n+1))
  obtain ⟨h,hl,hu⟩:=exists_rat_btwn xh
  have hpos : (0:ℝ)<h := by linarith
  refine ⟨h,by exact_mod_cast xp.trans_lt hl,hu.le,xt.trans_lt hl,?_⟩
  intro k hk
  let j:=⌊(k:ℝ)/H⌋₊
  have m : (j:ℝ)≤(k:ℝ)/(h:ℝ) := (Nat.floor_le (show 0≤(k:ℝ)/H by positivity)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hu.le)
  have n1 : (k:ℝ)/(h:ℝ)<(j:ℝ)+1 := by
    have v:= (xk k (Finset.mem_range.mpr (by omega))).trans_lt hl
    have k1:=(div_lt_iff₀ (show 0<(j:ℝ)+1 by positivity)).mp v
    exact (div_lt_iff₀ hpos).mpr (by linarith only [k1])
  have low : (j:ℚ)≤(k:ℚ)/h := by exact_mod_cast m
  have high : (k:ℚ)/h<(j:ℚ)+1 := by exact_mod_cast n1
  have a : (j:ℤ)≤((k:ℚ)/h).floor := Rat.le_floor_iff.mpr (by exact_mod_cast low)
  have b : ((k:ℚ)/h).floor<(j:ℤ)+1 := Rat.floor_lt_iff.mpr (by exact_mod_cast high)
  change ((k:ℚ)/h).floor.toNat=j
  omega

theorem rational_slack {σ err : ℝ} (sp : 0<σ) (ep : 0<err) :
    ∃ s : ℚ, 0<s ∧ σ≤(s:ℝ) ∧ (s:ℝ)<σ+err := by
  obtain ⟨s,l,h⟩:=exists_rat_btwn (show σ<σ+err by linarith)
  exact ⟨s,by exact_mod_cast sp.trans l,l.le,h⟩

end NoFourCircle.BandwidthImplementation
