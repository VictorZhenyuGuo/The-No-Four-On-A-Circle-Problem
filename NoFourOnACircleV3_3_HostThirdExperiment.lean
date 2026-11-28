import NoFourOnACircleV3_3_HostThirdRaw
import NoFourOnACircleV3_2_ThirdExperiment

/-! # A concrete finite third matching sampler on every actual host history -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open ThirdLayer.ThirdSpread JointPattern
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid ThirdGraph TwoColourPopulation
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2048

abbrev LastLayer {c n host} (E : HostPopulation.Construction c n host) :=
  E.population.Ω→Population (Finset ThirdLayer.Site)

def unionLaw {c n host} (E : HostPopulation.Construction c n host) (last : LastLayer E) : Population (Finset ThirdLayer.Site) :=
  { Ω:=Σi : E.population.Ω,(last i).Ω
    outcome:=fun ij=>HostTransfer.oldUnion E ij.1∪(last ij.1).outcome ij.2
    mass:=fun ij=>E.population.mass ij.1*(last ij.1).mass ij.2
    nonneg:=fun ij=>mul_nonneg (E.population.nonneg _) ((last _).nonneg _)
    total:=by rw [Fintype.sum_sigma];simp_rw [←Finset.mul_sum,Population.total,mul_one];exact E.population.total }

def weightBound (H : ℚ) :=(2:ℚ)^513*(9*H)^4

def ConditionalSpread {c n host} (E : HostPopulation.Construction c n host) (last : LastLayer E) : Prop :=
  ∀j (P : Finset ThirdLayer.Site),P⊆grid n→P.card≤4→
    (last j).average (fun V=>event V P)≤
      2*(∏p∈P,(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p)/(n:ℚ)^P.card

def physical {c n host} (E : HostPopulation.Construction c n host) (window : LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (j : E.population.Ω) : ThirdGraph.History n where
  old := historyOld (HostTransfer.first E j) (HostTransfer.second E j)
  raw := (HostTransfer.modelData E).graphRaw (HostTransfer.first E j) (HostTransfer.second E j)
  base := (HostTransfer.modelData E).graphBase (HostTransfer.first E j) (HostTransfer.second E j)
  nd := graph_base_nodup ..
  W := weightBound E.H
  σ := E.σ
  wp := by dsimp only [weightBound];positivity [E.width]
  slack := ⟨by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1,E.slack.2.2⟩
  bound p := graph_raw_bounds (HostTransfer.modelData E) window _ _ p
  lower := degrees.1
  upper := degrees.2

def actualLast {c n host} (E : HostPopulation.Construction c n host) (window : LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) : LastLayer E :=
  fun j=>push ((physical E window degrees j).layer E.window E.positive) (fun ys=>(ys.map coordinates).toFinset)

theorem actual_spread {c n host} (E : HostPopulation.Construction c n host) (window : LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    ConditionalSpread E (actualLast E window degrees):=by
  intro j P pg cut
  let h:=physical E window degrees j
  let Q:=indices n P
  have image : (Q.map coordinates).toFinset=P:=index_label pg
  have nd : Q.Nodup:=Finset.nodup_toList _
  have ln : Q.length=P.card:=by rw [←image,List.toFinset_card_of_nodup (nd.map (coordinates_injective n)),List.length_map]
  have cap : Q.length≤(B n)^10001:=by
    have a : 2≤B n:=by have :=E.window.base;omega
    rw [ln]
    exact (cut.trans (show 4≤2^2 by decide)).trans ((Nat.pow_le_pow_left a 2).trans (pow_le_pow_right₀ (by omega) (by decide)))
  have ev (ys : List (FirstLineGraph.Site n)) : event (ys.map coordinates).toFinset P=occurs Q ys := by
    have iff : P⊆(ys.map coordinates).toFinset ↔ ∀p∈Q,p∈ys := by
      rw [←image]
      constructor
      · intro all p hp
        obtain ⟨u,hu,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp (all (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))))
        exact coordinates_injective n eq ▸hu
      · intro all x hx
        obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx);exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,all p hp,rfl⟩)
    simp [event,occurs,iff]
  have prod : (Q.map h.raw).prod=∏p∈P,(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p:=by
    rw [←image,List.prod_toFinset _ (nd.map (coordinates_injective n)),List.map_map]
    rfl
  change (push (h.layer E.window E.positive) _).average _≤_
  rw [push_average]
  simp_rw [ev]
  have u:=h.upper_spread E.window E.positive Q nd cap
  rw [prod,ln] at u
  apply u.trans_eq
  rw [one_div_pow];ring

end
end NoFourCircle.HostThird
