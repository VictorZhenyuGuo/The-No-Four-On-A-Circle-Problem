import NoFourOnACircleV3_3_HostProbeKernel
import NoFourOnACircleV3_2_FormalProbeLoss

namespace NoFourCircle.HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.TwoAxisRoots AxisVacancy FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

def hostBase (n : ℕ) (host : Finset GridPoint) (heavy : Site→Site→Bool) (a : Axis) : Finset Chord :=
  (reflectedPairs (grid n) heavy a).filter (fun g=>point g.1∈host ∧ point g.2∈host)

/-- Independent product with the manuscript's actual rank kernels.
The old site is the first endpoint of a chord, the new root the second. -/
def chordWeight (n : ℕ) (host : Finset GridPoint) (H α β : ℚ) (normal : Axis→GridPoint) (a : Axis) (g : Chord) : ℚ :=
  (α*β*HostAxisClipping.own n host H (normal a) (FirstSource.point g.2,FirstSource.point g.1))/(n:ℚ)^2

theorem paper_formal_loss (n : ℕ) (np : 1≤n) (host : Finset GridPoint) (H α β : ℚ) (hp : 2<H)
    (ai : 0≤α ∧ α≤1) (bi : 0≤β ∧ β≤1) (normal : Axis→GridPoint)
    (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (T : Finset Site) (A : List Axis) :
    let b:=hostBase n host heavy
    let w:=chordWeight n host H α β normal
    |independent b w A-regular b w D T A|≤
      (4*(1+D.card:ℚ)*H/n)*A.length*(T.card+2*A.length)*H^A.length := by
  intro b w
  have n1 : (1:ℚ)≤n:=by exact_mod_cast np
  have nn : (0:ℚ)<n:=by linarith
  have h0 : 0≤H:=by linarith
  let z:=H/(n:ℚ)^2
  have zp : 0≤z:=by dsimp [z]; positivity
  have ab := mul_le_mul ai.2 bi.2 bi.1 zero_le_one
  have per (a g) : 0≤w a g ∧ w a g≤z := by
    have ⟨fp,fc⟩:=HostAxisClipping.own_valid n host H hp (normal a) (FirstSource.point g.2,FirstSource.point g.1)
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg ai.1 bi.1) fp) (sq_nonneg _),
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (by simpa using ab) fp).trans (by simpa using fc)) (sq_nonneg _)⟩
  have sum_cap (a) (S : Finset Chord) : (∑g∈S,w a g)≤S.card*z := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) (fun g _=> (per a g).2)
  apply independent_loss b w D H (4*(1+D.card:ℚ)*H/n) (by linarith) (by positivity) (fun a g _=>(per a g).1) _ _ T A
  · intro a
    have c : ((b a).card:ℚ)≤(n:ℚ)^2:=by exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun g : Chord=>point g.1∈host ∧ point g.2∈host) _)).trans ((pair_count (grid n) heavy a).trans (grid_card n))
    exact (sum_cap a _).trans ((mul_le_mul_of_nonneg_right c zp).trans_eq (by dsimp [z];field_simp))
  · intro a S
    have cnt : (((b a).filter (nearPins D S)).card:ℚ)≤S.card*(4*(1+D.card*n:ℚ)):=by
      have sub : (b a).filter (nearPins D S) ⊆ (reflectedPairs (grid n) heavy a).filter (nearPins D S) := fun g hg=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,(Finset.mem_filter.mp hg).2⟩
      exact_mod_cast (Finset.card_le_card sub).trans (near_count n heavy a D nz S)
    have relax : 1+(D.card:ℚ)*n≤(1+D.card:ℚ)*n:=by linarith only [n1]
    apply (sum_cap a _).trans ((mul_le_mul_of_nonneg_right cnt zp).trans _)
    calc
      _ ≤ (S.card:ℚ)*(4*((1+D.card:ℚ)*n))*z := by gcongr
      _ = _ := by dsimp [z];field_simp

end
end NoFourCircle.HostProbe
