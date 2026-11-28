import NoFourOnACircleV3_2_ThirdSampler
import NoFourOnACircleV3_2_ThirdDegreeScale
import NoFourOnACircleV3_2_ThirdLoads
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource RootTestGeometry FirstLineGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder RootTestVariance JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 450000
set_option exponentiation.threshold 12000

def physical {c n} (E : Construction c n) (window : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (j : E.population.Ω) : ThirdGraph.History n where
  old := historyOld ((asExperiment E).first j) ((asExperiment E).second j)
  raw := squareRaw E ((asExperiment E).first j) ((asExperiment E).second j)
  base := activeBase E ((asExperiment E).first j) ((asExperiment E).second j)
  nd := active_nodup ..
  W := weightBound E.H
  σ := E.σ
  wp := by dsimp only [weightBound];positivity [E.width]
  slack := ⟨by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1,E.slack.2.2⟩
  bound p := raw_bounds E window.first window.second _ _ _ (square_coords_mem p)
  lower := degrees.1
  upper := degrees.2

def actualLast {c n} (E : Construction c n) (window : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) : LastLayer E :=
  fun j=>push ((physical E window degrees j).layer E.window E.positive) (fun ys=>(ys.map coordinates).toFinset)

theorem actual_spread {c n} (E : Construction c n) (window : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    ConditionalSpread E (actualLast E window degrees):=by
  intro j P pg cut
  let X:=asExperiment E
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
  have prod : (Q.map h.raw).prod=∏p∈P,(model E).actual (X.first j) (X.second j) p:=by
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
end NoFourCircle.ThirdGraph
