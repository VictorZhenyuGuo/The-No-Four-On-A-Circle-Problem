import NoFourOnACircleV3_2_DensityGeometry
/-! # A uniform explicit denominator bound on every site of the genuine square -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem ordinary_height {r : ℕ} {d : Direction} (mem : d∈inventory r) (hs : special d=false) : 2≤height d := by
  obtain ⟨_,forwardD,_⟩:=Finset.mem_filter.mp (Finset.mem_toList.mp mem)
  have nz : 0<height d := by
    by_contra! bad
    have a : d.1=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    have b : d.2=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    simp [FirstDirections.forward,a,b] at forwardD
  have one : height d≠1:=of_decide_eq_false hs
  omega

/-- Both estimates matter: half controls a single factor and 8/h³ makes
the logarithm of the entire ordinary product summable over directions. -/
theorem local_ordinary {c n} (E : Construction c n) (p d : ThirdLayer.Site) (hp : p∈grid n)
    (mem : d∈inventory (R n)) (ordinary : special d=false) :
    0≤ordinaryDensity (model E) d p ∧ 2*ordinaryDensity (model E) d p≤1 ∧
      ordinaryDensity (model E) d p≤8/(height d:ℚ)^3 := by
  let L:=prunedLine n d p
  let v (u : ThirdLayer.Site):=(model E).pairDensity (ProbeGraph.axisOf p u)
  let M:=min 1 (8/(height d:ℚ)^2)
  let h:ℚ:=height d
  have h2 : 2≤h := by dsimp [h];exact_mod_cast ordinary_height mem ordinary
  have h0 : 0<h := lt_of_lt_of_le (by norm_num) h2
  have n0 : 0<(n:ℚ):=by exact_mod_cast E.positive
  have hm : 0≤M:=le_min zero_le_one (by positivity)
  have one (u) (hu : u∈L) : 0≤v u ∧ v u≤M := by
    obtain ⟨inside,ne⟩:=List.mem_filter.mp hu
    obtain ⟨inGrid,along⟩:=List.mem_filter.mp inside
    constructor
    · change 0≤(_ :ℕ)/(n:ℚ)^2
      positivity
    · exact chord_ratio E d p u mem hp (Finset.mem_toList.mp inGrid) (of_decide_eq_true ne).symm along
  have cap (xs : List ThirdLayer.Site) (inc : ∀x∈xs,x∈L) :
      0≤FractionalClipping.total xs v ∧ FractionalClipping.total xs v≤(xs.length:ℚ)*M := by
    induction xs with
    | nil => simp [FractionalClipping.total]
    | cons u xs ih =>
      obtain ⟨bl,br⟩:=ih (fun t ht=>inc t (List.mem_cons_of_mem u ht))
      obtain ⟨ul,ur⟩:=one u (inc u List.mem_cons_self)
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at bl br ⊢
      exact ⟨add_nonneg ul bl,(add_le_add ur br).trans_eq (by ring)⟩
  have cut:=cap L (fun _ hm=>hm)
  have geo : (L.length:ℚ)*h≤n := by
    dsimp only [L,h];exact_mod_cast pruned_length d p hp (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2
  have hM : FractionalClipping.total L v/(n:ℚ)≤M/h := by
    apply (div_le_div_iff₀ n0 h0).mpr
    have aux:=mul_le_mul_of_nonneg_right cut.2 h0.le
    have b:=mul_le_mul_of_nonneg_right geo hm
    linarith only [aux,b]
  change 0≤FractionalClipping.total L v/(n:ℚ) ∧ 2*(FractionalClipping.total L v/(n:ℚ))≤1 ∧
    FractionalClipping.total L v/(n:ℚ)≤8/h^3
  refine ⟨div_nonneg cut.1 n0.le,?_,?_⟩
  · have e:=(div_le_div_of_nonneg_right (min_le_left 1 (8/h^2)) h0.le)
    have half : 1/h≤1/2 := (div_le_div_iff₀ h0 (by norm_num : (0:ℚ)<2)).mpr (by linarith only [h2])
    linarith only [hM.trans (e.trans half)]
  · exact hM.trans ((div_le_div_of_nonneg_right (min_le_right 1 (8/h^2)) h0.le).trans_eq (by ring))

private theorem telescoping (r : ℕ) :
    (∑j∈Finset.range r,((1:ℚ)/((j:ℚ)+1)-1/((j:ℚ)+2)))=1-1/((r:ℚ)+1) := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [Finset.sum_range_succ,ih];push_cast;ring

theorem ordinary_sum {c n} (E : Construction c n) (p : ThirdLayer.Site) (hp : p∈grid n) :
    (((model E).dirs.filter (fun d=> !special d)).map (fun d=>ordinaryDensity (model E) d p)).sum≤64 := by
  let r:=R n
  let D:=(FirstDirections.heavy r).filter (fun d=>special d=false)
  let f:=fun d=>ordinaryDensity (model E) d p
  have asSum : (((model E).dirs.filter (fun d=> !special d)).map f).sum=∑d∈D,f d := by
    change (((inventory r).filter (fun d=> !special d)).map f).sum=_
    have nd : (inventory r).Nodup := Finset.nodup_toList _
    rw [←List.sum_toFinset _ (nd.filter (fun d=> !special d))]
    congr 1
    ext d;simp [D,inventory]
  rw [asSum]
  have levels {d} (inD : d∈D) : 2≤height d ∧ height d≤r := by
    obtain ⟨weight,sp⟩:=Finset.mem_filter.mp inD
    exact ⟨ordinary_height (Finset.mem_toList.mpr weight) sp,(FirstDirections.mem_box ..).mp (Finset.mem_filter.mp weight).1⟩
  have inside : ∀d∈D,height d-2∈Finset.range r := by
    intro d hd;obtain ⟨low,high⟩:=levels hd;exact Finset.mem_range.mpr (by omega)
  rw [←Finset.sum_fiberwise_of_maps_to inside f]
  have term (j : ℕ) (_ : j∈Finset.range r) :
      (∑d∈D.filter (fun v=>height v-2=j),f d) ≤ 64*(1/((j:ℚ)+1)-1/((j:ℚ)+2)) := by
    let F:=D.filter (fun v=>height v-2=j)
    have hlevel {d} (hm : d∈F) : height d=j+2 := by
      obtain ⟨mem,eq⟩:=Finset.mem_filter.mp hm
      have ord:=(levels mem).1;omega
    have card : F.card≤8*(j+2) := (Finset.card_le_card (show F⊆(FirstDirections.heavy r).filter (fun d=>height d=j+2) by
      intro d hd;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1,hlevel hd⟩)).trans
      (count_shell r (j+2) (by omega))
    have one (d) (hd : d∈F) : f d≤8/((j:ℚ)+2)^3 := by
      obtain ⟨weight,ordinary⟩:=Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
      have loc:=(local_ordinary E p d hp (Finset.mem_toList.mpr weight) ordinary).2.2
      rw [hlevel hd] at loc
      simpa [f] using loc
    have mass:=Finset.sum_le_sum one
    rw [Finset.sum_const,nsmul_eq_mul] at mass
    have size : (F.card:ℚ)≤8*((j:ℚ)+2) :=by exact_mod_cast card
    apply mass.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans ?_)
    have jp : (0:ℚ)<(j:ℚ)+1:=by positivity
    have kp : (0:ℚ)<(j:ℚ)+2:=by positivity
    field_simp
    nlinarith only [sq_nonneg (j:ℚ),Nat.cast_nonneg (α:=ℚ) j]
  have total:=Finset.sum_le_sum term
  rw [←Finset.mul_sum,telescoping] at total
  have non : 0≤(1:ℚ)/((r:ℚ)+1) := by positivity
  exact total.trans (by linarith only [non])

/-- The denominator loss of the actual square's two-root multipliers is
bounded by the same absolute constant at every point, uniformly in R. -/
theorem square_denominator {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) : |(2*(model E).G p)⁻¹|≤(2:ℚ)^512 := by
  apply ordinary_denominator (model E) p 64 α β
  · intro d hd hs;have loc:=local_ordinary E p d hp hd hs;exact ⟨loc.1,loc.2.1⟩
  · exact ordinary_sum E p hp

end
end NoFourCircle.ThirdLayer.SquareReference
