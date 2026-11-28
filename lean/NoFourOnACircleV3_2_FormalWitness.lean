import NoFourOnACircleV3_2_FormalPruning
import NoFourOnACircleV3_2_RecordComparison

/-! # A variable witness union for formal line records -/
namespace NoFourCircle.FrozenLine
open FirstSource PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem positive_entry {n} (r : Demand n) (v : Entry r) (α β H : ℚ) (ap : 0≤α) (bp : 0≤β) (hp : 2<H) :
    0≤atom α β H v.1 v.2 := by
  rcases v with ⟨x,y⟩;cases x with
  | none => cases y with
            | none => exact zero_le_one
            | some _ => exact div_nonneg bp (Nat.cast_nonneg n)
  | some x => cases y with
              | none => exact div_nonneg ap (Nat.cast_nonneg n)
              | some y =>
                have k : 0≤K n H r.d x y:=by unfold K;split;exact (AxisAssignments.AllLine.grid_kernel_bounds _ hp _ _ _).1;exact zero_le_one
                exact mul_nonneg (mul_nonneg (div_nonneg ap (Nat.cast_nonneg _)) (div_nonneg bp (Nat.cast_nonneg _))) k

/-- The rectangles may overlap and each rectangle may pin a different pattern
of endpoints. Its exact cost counts both endpoints of each fully pinned chord.
An arbitrary signed integrand may depend on the complete line choice. -/
theorem formal_witness_bound {ι ω : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (au : α≤1) (bp : 0≤β) (bu : β≤1) (hp : 2<H) (nn : 0<n)
    (nz : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0)
    (bad : Finset (∀i,Entry (r i))) (W : Finset ω) (pin : ω→∀i,Requirements (r i))
    (cover : ∀u∈bad,∃w∈W,u∈requested (pin w)) (G : (∀i,Entry (r i))→ℚ) (K₀ : ℚ)
    (non : 0≤K₀) (lim : ∀u∈bad,|G u|≤K₀) :
    |∑u∈bad,G u*formalEntry α β H r u| ≤ K₀*∑w∈W,
      H^(∑i,(pin w i).1.pins*(pin w i).2.pins)/(n:ℚ)^(∑i,((pin w i).1.pins+(pin w i).2.pins)) := by
  let p:=formalEntry α β H r
  have pos (u) : 0≤p u:=Finset.prod_nonneg (fun i _=>positive_entry (r i) (u i) _ _ _ ap bp hp)
  have each (u) (hu : u∈bad) : |G u*p u|≤K₀*(∑w∈W,if u∈requested (pin w) then p u else 0) := by
    obtain ⟨w,hw,inW⟩:=cover u hu
    have bound:=Finset.single_le_sum (s:=W) (f:=fun v=>if u∈requested (pin v) then p u else 0)
      (fun _ _=>by dsimp only;split <;> first |exact pos _ | rfl) hw
    dsimp only at bound
    rw [if_pos inW] at bound
    rw [abs_mul,abs_of_nonneg (pos u)]
    exact mul_le_mul (lim u hu) bound (pos u) non
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum each).trans
  rw [←Finset.mul_sum,Finset.sum_comm];apply mul_le_mul_of_nonneg_left _ non
  apply Finset.sum_le_sum;intro w _
  rw [←Finset.sum_filter]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (s:=bad.filter (fun u=>u∈requested (pin w))) (t:=requested (pin w))
    (fun _ h=>(Finset.mem_filter.mp h).2) (fun u _ _=>pos u)).trans
  exact project_family r α β H ap au bp bu hp nn nz (pin w)

end
end NoFourCircle.FrozenLine
