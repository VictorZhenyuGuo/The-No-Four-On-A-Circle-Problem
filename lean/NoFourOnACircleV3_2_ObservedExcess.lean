import NoFourOnACircleV3_2_ResourceRepresentatives
import NoFourOnACircleV3_2_ThirdLoads
import NoFourOnACircleV3_2_TotalRawMean

/-! # Unconditional expected excess of each public address on the physical third graph -/
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource FirstLineGraph SecondGraph PaperScale TwoColourPopulation ThirdLayer
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable

def oldAt {c n} (E : Construction c n) (o : E.population.Ω) :=
  let X:=asExperiment E
  historyOld (n:=n) (X.first o) (X.second o)

def capAt {n} (v : Resource n (R n)) : ℚ:=coeff (R n) (role v)

def lossAt {c n} (E : Construction c n) (o : E.population.Ω) (v : Resource n (R n)) : ℚ:=
  if h : v∈pool (oldAt E o) then
    let X:=asExperiment E
    excess (physicalDegree E (X.first o) (X.second o) (vertexCode (oldAt E o) ⟨v,h⟩)) ((n:ℚ)*capAt v)
  else 0

theorem loss_nonneg {c n} (E : Construction c n) (o : E.population.Ω) (v) : 0≤lossAt E o v:=by
  unfold lossAt;split
  · exact le_max_right .. 
  · rfl

structure LoadCaps {c n} (E : Construction c n) (δ : ℚ) : Prop where
  line (i : Dir (R n)) (p : FirstLineGraph.Site n) (F : LineRecords.Record ThirdLayer.Site) :
    feasibleLine n (direction (R n) i) (coordinates p) F →
      (model E).lineReference (direction (R n) i) (coordinates p) F≤min 2 (coeff (R n) (slot 0 i)+δ)
  axis (i : Dir (R n)) (s : ℤ) (p u : FirstLineGraph.Site n) : axisSitesFor i s p u →
      (model E).axisReference (direction (R n) i) (axisOfLabel i s)≤min 2 (coeff (R n) (slot 1 i)+δ)

theorem public_loss {c n} (E : Construction c n) (w : MomentPaperWindow E) (cmp : physicalComparison E)
    (δ : ℚ) (ep : 0≤δ) (caps : LoadCaps E δ) (v : Resource n (R n)) (pub : isPublic v=true) :
    let X:=asExperiment E
    (∑o∈X.atoms,X.law.mass o*lossAt E o v)≤(n:ℚ)*(δ+rootError E):=by
  intro X
  have pos : 0≤(n:ℚ)*(δ+rootError E):=mul_nonneg (Nat.cast_nonneg _) (add_nonneg ep (root_error_scale E).1.le)
  have none (z : Resource n (R n)) (miss : ∀o,z∉pool (oldAt E o)) :
       (∑o∈X.atoms,X.law.mass o*lossAt E o z)≤(n:ℚ)*(δ+rootError E):=by
    simpa only [lossAt,dif_neg (miss _),mul_zero,Finset.sum_const_zero] using pos
  cases v with
  | privateAxis i t p=>contradiction
  | line i s=>
    by_cases ex : ∃p : FirstLineGraph.Site n,lineSitesFor i s p
    · obtain ⟨p,hp⟩:=ex
      change FirstLineGraph.intercept (direction (R n) i) p=s at hp
      subst s
      let d:=direction (R n) i;let x:=coordinates p;let θ:=coeff (R n) (slot 0 i)
      let Z (o : E.population.Ω):=total ((model E).line d x) ((model E).actual (X.first o) (X.second o))
      have mono (o) : lossAt E o (.line i (FirstLineGraph.intercept d p))≤excess (Z o) ((n:ℚ)*θ):=by
        unfold lossAt;split
        · rename_i h
          exact le_of_eq (congrArg (fun z=>excess z ((n:ℚ)*θ)) (line_degree E _ _ _ i p (congrArg Subtype.val ((vertexCode (oldAt E o)).symm_apply_apply _))))
        · exact le_max_right ..
      apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (mono o) (E.population.nonneg o))).trans
      refine (total_excess_rescale X.atoms E.population.mass Z n E.positive θ).le.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact line_excess E w cmp i x (square_coords_mem p) θ δ ep (caps.line i p)
    · exact none _ (fun _ h=>ex (line_witness _ i s h))
  | axis i s=>
    by_cases ex : ∃p u : FirstLineGraph.Site n,axisSitesFor i s p u
    · obtain ⟨p,u,hu⟩:=ex
      let m:=model E;let a:=axisOfLabel i s;let θ:=coeff (R n) (slot 1 i)
      let Z (o : E.population.Ω):=axisLoad m.heavy (X.first o) (X.second o) m.grid (m.raw (X.first o) (X.second o)) a
      have mono (o) : lossAt E o (.axis i s)≤excess (Z o) ((n:ℚ)*θ):=by
        unfold lossAt;split
        · have hist:=physical_history X m rfl E.support o
          exact le_of_eq (congrArg (fun z=>excess z ((n:ℚ)*θ)) (axis_degree E _ _ hist _ i s (congrArg Subtype.val ((vertexCode (oldAt E o)).symm_apply_apply _))))
        · exact le_max_right ..
      apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (mono o) (E.population.nonneg o))).trans
      refine (total_excess_rescale X.atoms E.population.mass Z n E.positive θ).le.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      have heq:=axis_from_sites i s p u hu
      have vb:=caps.axis i s p u hu
      rw [←heq] at vb
      have q:=axis_excess E w cmp i (coordinates p) (coordinates u) (fun h=>hu.1 (coordinates_injective n h)) ((alignment ..).mpr hu.2.1) θ δ ep vb
      dsimp only at q
      rw [heq] at q;exact q
    · exact none _ (fun _ h=>ex (axis_witness _ i s h))

end
end NoFourCircle.ThirdGraph
