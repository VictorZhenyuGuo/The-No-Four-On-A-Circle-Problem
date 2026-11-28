import NoFourOnACircleV3_3_HostThirdObservedExcess
import NoFourOnACircleV3_2_GlobalThirdClip

/-! # Total expected mass trimmed from the actual host weights -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid FractionalClipping ThirdGraph
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

theorem private_fits {c n host} (E : HostPopulation.Construction c n host) (wide : (100:ℚ)≤E.H) (room : E.H^2600≤(n:ℚ))
    (i : Role (R n)) : (2:ℚ)^513*(9*E.H)^4≤(n:ℚ)*coeff (R n) i:=by
  have r0 : (0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have rH : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have hh : (100:ℚ)≤E.H:=wide
  have h1 : 1≤E.H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have t0 := (type_range E.window.positiveR i).1
  rw [←coeff_cast] at t0
  have t : 1/(2*(R n:ℚ))^2≤coeff (R n) i:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact t0
  apply le_trans _ (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n))
  rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos (by positivity))]
  have constant : (2:ℚ)^513*9^4*4≤E.H^100:=(by norm_num : (2:ℚ)^513*9^4*4≤100^100).trans (pow_le_pow_left₀ (by norm_num) hh _)
  calc
    (2:ℚ)^513*(9*E.H)^4*(2*(R n:ℚ))^2≤(2:ℚ)^513*(9*E.H)^4*(2*E.H)^2:=by gcongr
    _=((2:ℚ)^513*9^4*4)*E.H^6:=by ring
    _≤E.H^100*E.H^6:=mul_le_mul_of_nonneg_right constant (pow_nonneg h0 _)
    _=E.H^106:=by rw [←pow_add]
    _≤E.H^2600:=pow_le_pow_right₀ h1 (by decide)
    _≤n:=room
def clippedAt {c n host} (E : HostPopulation.Construction c n host) (S T : List ThirdLayer.Site) :=
  ThirdClipping.clipped (physicalGraph S T) ((HostTransfer.modelData E).graphBase S T) ((HostTransfer.modelData E).graphRaw S T) (physicalCap S T)

theorem cap_nonnegative {n} (S T : List ThirdLayer.Site) (v : (physicalGraph (n:=n) S T).Vertex) : 0≤physicalCap S T v:=by
  apply mul_nonneg _ (Nat.cast_nonneg _);dsimp only [coeff];split <;> positivity

theorem loss_private {c n host} (E : HostPopulation.Construction c n host) (w : LoadWindow (HostTransfer.modelData E)) (wide : (100:ℚ)≤E.H) (room : E.H^2600≤(n:ℚ))
    (o : E.population.Ω) (i : Dir (R n)) (t : Bool) (p : FirstLineGraph.Site n) :
    lossAt E o (.privateAxis i t p)=0:=by
  let v:=Resource.privateAxis i t p
  unfold lossAt
  split
  · rename_i h
    have he : ((vertexCode (oldAt E o)).symm ((vertexCode (oldAt E o)) ⟨v,h⟩)).val=v:=congrArg Subtype.val ((vertexCode _).symm_apply_apply _)
    have b:=private_degree (HostTransfer.modelData E) (HostTransfer.first E o) (HostTransfer.second E o) _ i t p he
    have f:=private_fits E wide room (role v)
    have both:=graph_raw_bounds (HostTransfer.modelData E) w (HostTransfer.first E o) (HostTransfer.second E o) p
    have q : (HostTransfer.modelData E).graphDegree (HostTransfer.first E o) (HostTransfer.second E o) (vertexCode (oldAt E o) ⟨v,h⟩)≤(n:ℚ)*capAt v:=
      (b.trans (max_le (both.1.trans both.2) both.2)).trans f
    exact max_eq_right (sub_nonpos.mpr q)
  · rfl

private theorem pool_sum {c n host} (E : HostPopulation.Construction c n host) (o : E.population.Ω) :
    let S:=HostTransfer.first E o;let T:=HostTransfer.second E o;let G:=physicalGraph (n:=n) S T
    total (List.finRange G.vertexCount) (fun v=>excess ((HostTransfer.modelData E).graphDegree S T v) (physicalCap S T v))=
      ∑z∈pool (oldAt E o),lossAt E o z:=by
  intro S T G
  let old:=oldAt E o;let K:=pool (r:=R n) old
  let f (v : G.Vertex):=excess ((HostTransfer.modelData E).graphDegree S T v) (physicalCap S T v)
  have univ : (List.finRange G.vertexCount).toFinset=Finset.univ:=by ext;simp
  rw [total,←List.sum_toFinset _ (List.nodup_finRange _),univ]
  change (∑v : G.Vertex,f v)=_
  trans ∑z : K,f (vertexCode old z)
  · exact ((vertexCode old).sum_comp f).symm
  rw [←Finset.sum_coe_sort K (lossAt E o)]
  apply Finset.sum_congr rfl;intro z _
  have id : ((vertexCode old).symm (vertexCode old z)).val=z.val:=congrArg Subtype.val ((vertexCode old).symm_apply_apply _)
  rw [lossAt,dif_pos z.prop]
  apply congrArg (excess ((HostTransfer.modelData E).graphDegree S T (vertexCode old z)))
  change coeff _ (role (((vertexCode old).symm (vertexCode old z)).val))*n=(n:ℚ)*coeff _ (role z.val)
  rw [id,mul_comm]

theorem global_clip {c n host} (E : HostPopulation.Construction c n host) (w : LoadWindow (HostTransfer.modelData E)) (wide : (100:ℚ)≤E.H) (cmp : physicalComparison E)
    (δ : ℚ) (ep : 0≤δ) (caps : LoadCaps (HostTransfer.modelData E) δ) (room : E.H^2600≤(n:ℚ)) :
    (∑o∈HostTransfer.atoms E,E.population.mass o*total ((HostTransfer.modelData E).graphBase (HostTransfer.first E o) (HostTransfer.second E o))
      (fun p=>(HostTransfer.modelData E).graphRaw (HostTransfer.first E o) (HostTransfer.second E o) p-clippedAt E (HostTransfer.first E o) (HostTransfer.second E o) p))≤
      1800*(n:ℚ)^2*(R n:ℚ)^3*(δ+rootError E):=by

  let gap:=δ+rootError E
  have nn:=add_nonneg ep (root_error_scale E).1.le
  have limit (o) : total ((HostTransfer.modelData E).graphBase (HostTransfer.first E o) (HostTransfer.second E o)) (fun p=>(HostTransfer.modelData E).graphRaw (HostTransfer.first E o) (HostTransfer.second E o) p-
      clippedAt E (HostTransfer.first E o) (HostTransfer.second E o) p)≤∑z∈pool (oldAt E o),lossAt E o z:=by
    let S:=HostTransfer.first E o;let T:=HostTransfer.second E o
    have b:=(ThirdClipping.bounds (physicalGraph S T) ((HostTransfer.modelData E).graphBase S T) ((HostTransfer.modelData E).graphRaw S T) (physicalCap S T)
      (fun p=>(graph_raw_bounds (HostTransfer.modelData E) w S T p).1) (cap_nonnegative S T)).2.2
    exact b.trans_eq (pool_sum E o)
  apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (limit o) (E.population.nonneg o))).trans
  have price : 0≤(n:ℚ)*gap:=mul_nonneg (Nat.cast_nonneg _) nn
  have sum:=public_excess_sum (HostTransfer.atoms E) E.population.mass (oldAt E) (lossAt E) (fun o _=>E.population.nonneg _) (loss_nonneg E)
    (fun o _=>loss_private E w wide room o) _ price (fun z hz=> public_loss E w cmp δ ep caps z (by
      rcases Finset.mem_union.mp hz with m|m <;> obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp m <;> rfl))
  apply sum.trans
  have u : ((2*(inventory (R n)).length*(8*R n*n+1):ℕ):ℚ)≤1800*(n:ℚ)*(R n:ℚ)^3:=by exact_mod_cast count_cubic E.positive E.window.positiveR
  exact (mul_le_mul_of_nonneg_right u price).trans_eq (by dsimp only [gap];ring)

end
end NoFourCircle.HostThird
