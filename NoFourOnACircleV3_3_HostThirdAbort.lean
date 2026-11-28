import NoFourOnACircleV3_3_HostThirdExperiment
import NoFourOnACircleV3_3_HostSpread
import NoFourOnACircleV3_2_ThirdAbort

/-! # Actual host probability of aborting the third matching for a bad codegree -/
namespace NoFourCircle.HostThird
open FirstDirections SecondGraph FirstSource SecondGeometry PaperPattern.Rejection RootTestGeometry
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.AxisVacancy PaperScale TwoColourPopulation FirstLineGraph JointPattern JointPattern.Codegree
open ThirdLayer.ThirdSpread BandwidthImplementation Filter ThirdGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 700000
set_option exponentiation.threshold 10003

theorem labels_old {c n host} (E : HostPopulation.Construction c n host) (j : E.population.Ω) :
    (oldBoth (historyOld (n:=n) (HostTransfer.first E j) (HostTransfer.second E j))).image label=(HostTransfer.oldUnion E j).image point := by
  ext z;constructor
  · rintro h;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨coordinates p,by simpa [oldBoth,HostTransfer.oldUnion] using hp,rfl⟩
  · rintro h;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
    have history:=HostTransfer.physical_history E (HostTransfer.modelData E).model rfl j
    have pg : x∈grid n:=by
      rcases Finset.mem_union.mp hx with ht|ht
      · exact history.first x (List.mem_toFinset.mp ht)
      · exact history.second x (List.mem_toFinset.mp ht)
    obtain ⟨p,rfl⟩:=coords_cover pg
    exact Finset.mem_image.mpr ⟨p,by simpa [oldBoth,HostTransfer.oldUnion] using hx,rfl⟩

theorem old_spread_twenty {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (A : Finset ThirdLayer.Site) (size : A.card≤80) :
    marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) A≤4*(2*W E.H/(n:ℚ))^A.card := by
  have big : 80≤(B n)^10001 := by
    have base : 2≤B n:=by have z:=E.window.base;omega
    have low : 80≤(B n)^7:=(by decide : 80≤2^7).trans (Nat.pow_le_pow_left base 7)
    exact low.trans (pow_le_pow_right₀ (by omega) (by decide))
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have a0 : 0≤E.α:=w.first.1
  have ml : 0≤E.μ := by unfold HostPopulation.Construction.α at a0;exact nonneg_of_mul_nonneg_right a0 (by exact_mod_cast E.positive : (0:ℚ)<n)
  exact HostTransfer.old_union_spread E ml w.first.2 hs A (size.trans big) (size.trans big)

/-- Aborting for a bad codegree is evaluated in the actual, unlabelled old
population. All coefficients of the fortieth-moment count are explicit. -/
theorem codegree_abort : ∀ᶠ n : ℕ in atTop,∀{c : ℝ} (host : Finset GridPoint) (E : HostPopulation.Construction c n host) (_window : LoadWindow (HostTransfer.modelData E)),
    (∑j∈(HostTransfer.atoms E),if ¬(ThirdGraph.graph (R n) (historyOld (n:=n) (HostTransfer.first E j) (HostTransfer.second E j))).CodegreeCap (codeLimit n)
       then E.population.mass j else 0)≤ (13122:ℚ)*(R n:ℚ)^6*3^40*(4*(2*W E.H)^80)/(n:ℚ)^2 := by
  filter_upwards [cutoff_40] with n cut
  intro c host E w
  let r:=R n;let res:=Pools.resources (directions r) r n
  let M:=fun j:E.population.Ω=>(HostTransfer.oldUnion E j).image point
  let C:=4*(2*W E.H)^80;let μ:=1/(n:ℚ)
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n from E.positive)
  have wp : 1≤2*W E.H:=by
    have a := one_le_pow₀ (by linarith only [E.width] : (1:ℚ)≤1+E.H) (n:=4)
    linarith only [a]
  have spread (F : Finset GridPoint) (sz:F.card≤80) : marginal (HostTransfer.atoms E) E.population.mass M F≤C*μ^F.card:=by
    have pinj : Function.Injective (loc : GridPoint→ThirdLayer.Site):=fun x y eq=>by cases x;cases y;cases eq;rfl
    have card : (F.image loc).card=F.card:=Finset.card_image_of_injective _ pinj
    have a:=old_spread_twenty E w (F.image loc) (card ▸sz)
    have same (j : E.population.Ω) : F⊆M j ↔ F.image loc⊆HostTransfer.oldUnion E j:=by
      constructor
      · intro all x hx;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨z,hz,eq⟩:=Finset.mem_image.mp (all hp);exact congrArg loc eq ▸hz
      · intro all x hx;exact Finset.mem_image.mpr ⟨loc x,all (Finset.mem_image_of_mem _ hx),by cases x;rfl⟩
    have ev (j) : event (M j) F=event (HostTransfer.oldUnion E j) (F.image loc):=by simp only [event,same]
    unfold marginal at a ⊢;simp_rw [ev];rw [card] at a
    apply a.trans;dsimp only [C,μ]
    rw [div_pow,one_div_pow,div_eq_mul_inv,mul_assoc,one_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ wp sz) (inv_nonneg.mpr (pow_nonneg np.le F.card))) (by norm_num)
  have facts:=paper_codegrees_at n cut 80 μ C (by dsimp [μ];positivity) (by dsimp [C];positivity)
    (by dsimp [μ];rw [mul_one_div_cancel np.ne']) (HostTransfer.atoms E) E.population.mass M (fun j _=>E.population.nonneg j) spread ∅ (by simp) (by simp)
  let test:=fun k (j : E.population.Ω)=>(n:ℝ)^(1/10:ℝ)<count n (M j) k
  have one (k) (mem : k∈res) : JointPattern.History.badMass (HostTransfer.atoms E) E.population.mass M ∅ (test k)≤3^40*C/(n:ℚ)^4:=by
    have legal:=Pools.admissible (directions r) r n (fun d hd=>nz_dir hd) k mem
    apply (le_div_iff₀ (pow_pos np 4)).mpr;rw [mul_comm]
    cases k with
    | lineAxis L A => simpa [JointPattern.History.badMass,test,count] using facts.1 L A legal
    | twoAxes A B => simpa [JointPattern.History.badMass,test,count] using facts.2 A B legal
  have ub:=JointPattern.History.union_bound (HostTransfer.atoms E) E.population.mass M ∅ (fun j _=>E.population.nonneg j) res test
  have dom : (∑j∈(HostTransfer.atoms E),if ¬(ThirdGraph.graph r (historyOld (n:=n) (HostTransfer.first E j) (HostTransfer.second E j))).CodegreeCap (codeLimit n)
        then E.population.mass j else 0)≤JointPattern.History.badMass (HostTransfer.atoms E) E.population.mass M ∅ (fun j=>∃k∈res,test k j):=by
    unfold JointPattern.History.badMass;apply Finset.sum_le_sum;intro j _
    by_cases b:¬(ThirdGraph.graph r (historyOld (n:=n) (HostTransfer.first E j) (HostTransfer.second E j))).CodegreeCap (codeLimit n)
    · obtain ⟨k,hk,h⟩:=ThirdGraph.failed_codegree _ E.positive b
      rw [labels_old E j] at h
      simp only [if_pos b,if_pos (show ∃k∈res,test k j from ⟨k,hk,h⟩),JointPattern.event,Finset.empty_subset,if_true,mul_one,le_refl]
    · simp only [if_neg b,JointPattern.event,Finset.empty_subset,if_true,mul_one]
      split <;> first | exact E.population.nonneg j | rfl
  have many:= (Pools.geometric_counts (directions r) E.window.positiveR E.positive (fun _ h=>small_dir h)).2
  have card : (res.card:ℚ)≤13122*(n:ℚ)^2*(r:ℚ)^6:=by exact_mod_cast many
  apply (dom.trans (ub.trans (Finset.sum_le_sum one))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right card (by dsimp [C];positivity)).trans
  dsimp only [C,r]
  exact le_of_eq (by field_simp)

end
end NoFourCircle.HostThird
