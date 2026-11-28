import NoFourOnACircleV3_2_ObservedExcess
import NoFourOnACircleV3_2_ThirdPrivateBudget

/-! # Total weight lost to simultaneous clipping on the physical graph -/
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource FirstLineGraph SecondGraph PaperScale TwoColourPopulation ThirdLayer
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable

def physicalCap {n} (S T : List ThirdLayer.Site) (v : (physicalGraph (n:=n) S T).Vertex) : ℚ:=
  coeff (R n) ((physicalGraph S T).vertexType v)*n

def clippedAt {c n} (E : Construction c n) (S T : List ThirdLayer.Site) :=
  ThirdClipping.clipped (physicalGraph S T) (activeBase E S T) (squareRaw E S T) (physicalCap S T)

theorem cap_nonnegative {n} (S T : List ThirdLayer.Site) (v : (physicalGraph (n:=n) S T).Vertex) : 0≤physicalCap S T v:=by
  apply mul_nonneg _ (Nat.cast_nonneg _);dsimp only [coeff];split <;> positivity

theorem loss_private {c n} (E : Construction c n) (w : MomentPaperWindow E) (room : E.H^2600≤(n:ℚ))
    (o : E.population.Ω) (i : Dir (R n)) (t : Bool) (p : FirstLineGraph.Site n) :
    lossAt E o (.privateAxis i t p)=0:=by
  let X:=asExperiment E;let v:=Resource.privateAxis i t p
  unfold lossAt
  split
  · rename_i h
    have he : ((vertexCode (oldAt E o)).symm ((vertexCode (oldAt E o)) ⟨v,h⟩)).val=v:=congrArg Subtype.val ((vertexCode _).symm_apply_apply _)
    have b:=private_degree E (X.first o) (X.second o) _ i t p he
    have f:=private_fits E w room (role v)
    have both:=raw_bounds E w.first w.second (X.first o) (X.second o) (coordinates p) (square_coords_mem p)
    have q : physicalDegree E (X.first o) (X.second o) (vertexCode (oldAt E o) ⟨v,h⟩)≤(n:ℚ)*capAt v:=
      (b.trans (max_le (both.1.trans both.2) both.2)).trans f
    exact max_eq_right (sub_nonpos.mpr q)
  · rfl

private theorem pool_sum {c n} (E : Construction c n) (o : E.population.Ω) :
    let X:=asExperiment E;let S:=X.first o;let T:=X.second o;let G:=physicalGraph (n:=n) S T
    total (List.finRange G.vertexCount) (fun v=>excess (physicalDegree E S T v) (physicalCap S T v))=
      ∑z∈pool (oldAt E o),lossAt E o z:=by
  intro X S T G
  let old:=oldAt E o;let K:=pool (r:=R n) old
  let f (v : G.Vertex):=excess (physicalDegree E S T v) (physicalCap S T v)
  have univ : (List.finRange G.vertexCount).toFinset=Finset.univ:=by ext;simp
  rw [total,←List.sum_toFinset _ (List.nodup_finRange _),univ]
  change (∑v : G.Vertex,f v)=_
  trans ∑z : K,f (vertexCode old z)
  · exact ((vertexCode old).sum_comp f).symm
  rw [←Finset.sum_coe_sort K (lossAt E o)]
  apply Finset.sum_congr rfl;intro z _
  have id : ((vertexCode old).symm (vertexCode old z)).val=z.val:=congrArg Subtype.val ((vertexCode old).symm_apply_apply _)
  rw [lossAt,dif_pos z.prop]
  apply congrArg (excess (physicalDegree E S T (vertexCode old z)))
  change coeff _ (role (((vertexCode old).symm (vertexCode old z)).val))*n=(n:ℚ)*coeff _ (role z.val)
  rw [id,mul_comm]

theorem global_clip {c n} (E : Construction c n) (w : MomentPaperWindow E) (cmp : physicalComparison E)
    (δ : ℚ) (ep : 0≤δ) (caps : LoadCaps E δ) (room : E.H^2600≤(n:ℚ)) :
    let X:=asExperiment E
    (∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o))
      (fun p=>squareRaw E (X.first o) (X.second o) p-clippedAt E (X.first o) (X.second o) p))≤
      1800*(n:ℚ)^2*(R n:ℚ)^3*(δ+rootError E):=by
  intro X
  let gap:=δ+rootError E
  have nn:=add_nonneg ep (root_error_scale E).1.le
  have limit (o) : total (activeBase E (X.first o) (X.second o)) (fun p=>squareRaw E (X.first o) (X.second o) p-
      clippedAt E (X.first o) (X.second o) p)≤∑z∈pool (oldAt E o),lossAt E o z:=by
    let S:=X.first o;let T:=X.second o
    have b:=(ThirdClipping.bounds (physicalGraph S T) (activeBase E S T) (squareRaw E S T) (physicalCap S T)
      (fun p=>(raw_bounds E w.first w.second S T _ (square_coords_mem p)).1) (cap_nonnegative S T)).2.2
    exact b.trans_eq (pool_sum E o)
  apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (limit o) (E.population.nonneg o))).trans
  have price : 0≤(n:ℚ)*gap:=mul_nonneg (Nat.cast_nonneg _) nn
  have sum:=public_excess_sum X.atoms X.law.mass (oldAt E) (lossAt E) (fun o _=>E.population.nonneg _) (loss_nonneg E)
    (fun o _=>loss_private E w room o) _ price (fun z hz=> public_loss E w cmp δ ep caps z (by
      rcases Finset.mem_union.mp hz with m|m <;> obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp m <;> rfl))
  apply sum.trans
  have u : ((2*(inventory (R n)).length*(8*R n*n+1):ℕ):ℚ)≤1800*(n:ℚ)*(R n:ℚ)^3:=by exact_mod_cast count_cubic E.positive E.window.positiveR
  exact (mul_le_mul_of_nonneg_right u price).trans_eq (by dsimp only [gap];ring)

end
end NoFourCircle.ThirdGraph
