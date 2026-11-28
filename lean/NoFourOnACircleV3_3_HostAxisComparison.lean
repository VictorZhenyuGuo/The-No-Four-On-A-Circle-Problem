import NoFourOnACircleV3_3_HostAxisOmissions
import NoFourOnACircleV3_3_HostReferenceLosses
import NoFourOnACircleV3_3_HostThirdReferenceTailBounds
import NoFourOnACircleV3_3_HostAxisMoments

/-! # Actual and formal second moments on the true host support -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstDirections FirstLineGraph SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def axisMoment {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,E.population.mass o*(axisLoad m.heavy (HostTransfer.first E o) (HostTransfer.second E o)
    m.grid (m.raw (HostTransfer.first E o) (HostTransfer.second E o)) a/(n:ℚ))^2

def physicalRetained {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :=
  retained (angleSet n) (reflectedSupport E a) (actualPair E a)/(n:ℚ)^2

def formalMoment {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (a : Axis) :=
  (1-(HostTransfer.modelData E).model.occupancy a)*((HostTransfer.modelData E).model.axisReference d a)^2

def reflectedAligned {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (a : Axis) :=
  reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned d) a

def formalRetained {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (a : Axis) :=
  let m:=(HostTransfer.modelData E).model
  retained (angleSet n) (reflectedAligned E d a)
    (fun e f=>(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f)/(n:ℚ)^4

theorem reflectedAligned_subset {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (a : Axis) :
    reflectedAligned E d a⊆reflectedPairs (grid n) (aligned d) a := by
  intro e he
  obtain ⟨p,q,rest⟩:=(mem_pairs ..).mp he
  exact (mem_pairs ..).mpr ⟨HostTransfer.loc_in_grid _ ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp p)).1,
    HostTransfer.loc_in_grid _ ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp q)).1,rest⟩

theorem full_pair_sum {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :
    axisMoment E a=(∑e∈reflectedSupport E a,∑f∈reflectedSupport E a,actualPair E a e f)/(n:ℚ)^2 := by
  apply HostTransfer.second_moment_eq (HostTransfer.atoms E) E.population.mass (HostTransfer.first E) (HostTransfer.second E)
    (HostTransfer.modelData E).model a n (HostThird.sites_nodup (HostTransfer.modelData E))
  intro j _ x hx
  apply List.mem_toFinset.mpr
  exact (List.mem_append.mp hx).elim (HostTransfer.first_in_host E j x) (HostTransfer.second_in_host E j x)

theorem retained_loss {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :
    |axisMoment E a-physicalRetained E a|≤omittedMass E a := by
  rw [full_pair_sum]
  apply scaled_omit _ _ _ _ (sq_nonneg _)

theorem host_referenceWeight {c n host} (E : HostPopulation.Construction c n host)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (d : Direction) (e : Chord)
    (hp : e.1∈(HostTransfer.modelData E).sites) :
    |referenceWeight (HostTransfer.modelData E).model d e|≤2*referenceCap E.H := by
  let m:=(HostTransfer.modelData E).model
  have one (tag : Bool) : |m.reference e.1 (.partner d tag e.2)|≤referenceCap E.H := by
    have h := HostThird.filtered_reference_cap (HostTransfer.modelData E) lw e.1 hp (.partner d tag e.2) m.dirs (List.Sublist.refl _)
    exact h
  change |(HostTransfer.modelData E).α*m.reference e.1 (.partner d false e.2)+(HostTransfer.modelData E).β*m.reference e.1 (.partner d true e.2)|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg lw.first.1,abs_of_nonneg lw.second.1,two_mul]
  exact add_le_add ((mul_le_mul lw.first.2 (one false) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    ((mul_le_mul lw.second.2 (one true) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem size_pay {c n host} (E : HostPopulation.Construction c n host) (hh : 100≤E.H) : 1+((angleSet n).card:ℚ)≤E.H^530 := by
  have rr : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have calcN : (angleSet n).card≤100*(R n)^2:=by simpa [angleSet,inventory] using heavy_rank (R n) E.window.positiveR
  have a:= (show ((angleSet n).card:ℚ)≤100*(R n:ℚ)^2 by exact_mod_cast calcN).trans
    (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) rr 2) (sq_nonneg _) (by linarith only [hh]))
  have h1 : (1:ℚ)≤E.H:=by linarith
  have b:=mul_le_mul_of_nonneg_right (by linarith : (2:ℚ)≤E.H) (pow_nonneg (zero_le_one.trans h1) 3)
  rw [←pow_succ'] at a b
  change ((angleSet n).card:ℚ)≤E.H^3 at a
  change 2*E.H^3≤E.H^4 at b
  apply (show 1+((angleSet n).card:ℚ)≤E.H^4 by linarith only [a,b,one_le_pow₀ h1 (n:=3)]).trans
  exact pow_le_pow_right₀ h1 (by decide)

theorem formal_exception_loss {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (_α : 0≤E.α ∧ E.α≤1)
    (_β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (hh : 100≤E.H) (d : Direction) (a : Axis) : |formalMoment E d a-formalRetained E d a|≤5*E.H^1590/(n:ℚ) := by
  let m:=(HostTransfer.modelData E).model
  let A:=reflectedAligned E d a
  let U:=E.H^530
  have gate v : |1-m.occupancy v|≤1:=by have h:=trial v;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have nz (v) (hv : v∈angleSet n) : v≠(0,0) := by
    have fw:= (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hv))).2.1
    rintro rfl;simp [FirstDirections.forward] at fw
  have wcap e (he : e∈A) : |referenceWeight m d e|≤U:=
    (host_referenceWeight E lw d e (List.mem_toFinset.mp ((mem_pairs ..).mp he).1)).trans ((referenceCap_power (by linarith only [hh] : 9≤E.H)).trans (pow_le_pow_right₀ (by linarith only [hh]) (by decide : 528≤530)))
  unfold formalMoment formalRetained
  rw [HostPairLoss.reference_second (HostTransfer.modelData E).model d a (HostThird.sites_nodup (HostTransfer.modelData E))]
  apply (scaled_omit _ _ _ _ (by positivity)).trans
  exact (HostPairLoss.reference_losses m d a (angleSet n) nz n E.positive A (reflectedAligned_subset E d a) U (size_pay E hh) (gate a) wcap).trans_eq (by dsimp [U];rw [←pow_mul])

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
