import NoFourOnACircleV3_3_HostOrdinaryOldSpread
import NoFourOnACircleV3_3_HostThirdRaw
import NoFourOnACircleV3_2_SpreadMajorant
import NoFourOnACircleV3_2_FrozenKernel

/-! # A one-old-mark majorant on each special support in the third layer -/
namespace NoFourCircle.ThirdLayer.HostThirdSpread
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation JointPattern JointPattern.History
open RootTestGeometry PaperPattern
noncomputable section
open ThirdSpread HostMergedRootLines
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024
attribute [local instance] Classical.propDecidable

export ThirdSpread (supportLine markedLine)

private theorem actual_mark (p d : Site) (S T : List Site) {x : Bool×Site}
    (hit : x∈kernelMarks (actualRecord d p S T)) :
    x.2∈S++T ∧ aligned d p x.2=true:=by
  have old (u) (h : S.find? (aligned d p)=some u) : u∈S++T ∧ aligned d p u=true:=⟨List.mem_append_left T (List.mem_of_find?_eq_some h),List.find?_some h⟩
  have new (u) (h : T.find? (aligned d p)=some u) : u∈S++T ∧ aligned d p u=true:=⟨List.mem_append_right S (List.mem_of_find?_eq_some h),List.find?_some h⟩
  unfold actualRecord at hit
  cases a:S.find? (aligned d p) <;> cases b:T.find? (aligned d p) <;>
    simp only [a,b,kernelMarks,List.mem_cons,List.not_mem_nil,or_false] at hit
  · subst x; exact new _ b
  · subst x; exact old _ a
  · rcases hit with rfl|rfl
    · exact old _ a
    · exact new _ b

theorem model_kernel_product {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (p : Site)
    (pg : p∈(HostTransfer.modelData E).sites) (j : E.population.Ω) :
    let m:=(HostTransfer.modelData E).model
    |m.actual (HostTransfer.first E j) (HostTransfer.second E j) p|≤(2:ℚ)^512*9^4*
      (((m.dirs.filter special).map (fun d=>markedLine m n (HostTransfer.oldUnion E j) d p)).prod):=by
  intro m
  let D:=HostTransfer.oldUnion E j
  let S:=HostTransfer.first E j;let T:=HostTransfer.second E j
  let L d:=markedLine m n D d p
  let f d:=m.response d p (actualRecord d p S T) false none
  have linepos (d) (u : Site) : 0≤(if u∈D then m.K d p u else 0):=by split;exact (HostThird.model_kernel_bounds (HostTransfer.modelData E) E.width d p u).1;exact le_refl _
  have one d : 1≤L d:=by
    dsimp [L,markedLine];exact le_add_of_nonneg_right (Finset.sum_nonneg (fun x _=>linepos d x))
  have hist:=HostTransfer.physical_history E m rfl j
  have bd d : 0≤f d ∧ f d ≤ (if special d then 9*L d else 1):=by
    apply factor_special_local m d p _ (L d) (one d) _ (fun a=>HostThird.compensate_uniform (HostTransfer.modelData E) lw a)
    intro x old _
    have on:=actual_mark p d S T old
    have ins : x.2∈supportLine n d p:=Finset.mem_filter.mpr ⟨(List.mem_append.mp on.1).elim (hist.first _) (hist.second _),on.2⟩
    have seen : x.2∈D:=(List.mem_append.mp on.1).elim (fun h=>Finset.mem_union_left _ (List.mem_toFinset.mpr h)) (fun h=>Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    have pay:=Finset.single_le_sum (s:=supportLine n d p) (f:=fun z=>if z∈D then m.K d p z else 0) (fun u _=>linepos d u) ins
    dsimp only at pay
    rw [if_pos seen] at pay
    exact ⟨(HostThird.model_kernel_bounds (HostTransfer.modelData E) E.width d p x.2).1,pay.trans (le_add_of_nonneg_left zero_le_one)⟩
  have product (ds : List Direction) :
      0≤Nibble.product (ds.map f) ∧ Nibble.product (ds.map f)≤9^(ds.filter special).length*((ds.filter special).map L).prod:=by
    induction ds with
    | nil=>simp [Nibble.product]
    | cons d ds ih=>
      have h:=bd d
      change 0≤f d*Nibble.product (ds.map f) ∧ _ 
      refine ⟨mul_nonneg h.1 ih.1,?_⟩
      have v:=mul_le_mul h.2 ih.2 ih.1 (by split;exact mul_nonneg (by norm_num) (zero_le_one.trans (one _));exact zero_le_one)
      change f d*Nibble.product (ds.map f)≤_
      cases sp:special d
      · simpa [sp] using v
      · simpa [sp,pow_succ] using v.trans_eq (show (if special d then 9*L d else 1)*(9^(ds.filter special).length*((ds.filter special).map L).prod)=
            (9^(ds.filter special).length*9)*(L d*((ds.filter special).map L).prod) by rw [if_pos sp];ring)
  have cap:=product m.dirs
  have nonnegative (ds : List Direction) : 0≤(ds.map L).prod:=by
    induction ds with
    | nil=>simp
    | cons d ds ih=>exact mul_nonneg (zero_le_one.trans (one d)) ih
  have non:=nonnegative (m.dirs.filter special)
  have den:=HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive w.first w.second p pg
  have receipt:=(mul_le_mul den (cap.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤9) (specials_four (R n))) non)) cap.1 (by positivity : 0≤(2:ℚ)^512))
  have raw : |m.raw S T p|≤(2:ℚ)^512*9^4*((m.dirs.filter special).map L).prod:=by
    unfold Model.raw;rw [div_eq_mul_inv,abs_mul,mul_comm]
    change |(2*m.G p)⁻¹| * |Nibble.product (m.dirs.map f)|≤_
    rw [abs_of_nonneg cap.1,mul_assoc];exact receipt
  unfold Model.actual weight
  split
  · rw [abs_zero];exact mul_nonneg (by positivity) non
  · exact raw

/-- The actual third-layer weight includes both the host mask and the
factor 2f. The geometric row carrier remains the full lattice line. -/
theorem physical_kernel_product {c n host} (E : HostPopulation.Construction c n host)
    (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (p : Site) (_pg : p∈grid n) (j : E.population.Ω) :
    let D:=HostTransfer.modelData E;let m:=D.model
    |D.masked (HostTransfer.first E j) (HostTransfer.second E j) p|≤(2:ℚ)^513*9^4*
      (((m.dirs.filter special).map (fun d=>markedLine m n (HostTransfer.oldUnion E j) d p)).prod):=by
  intro D m
  have pos d : 0≤markedLine m n (HostTransfer.oldUnion E j) d p := by
    apply add_nonneg zero_le_one
    apply Finset.sum_nonneg
    intro u _
    split
    · exact (HostThird.model_kernel_bounds D E.width d p u).1
    · rfl
  have prod : 0≤((m.dirs.filter special).map (fun d=>markedLine m n (HostTransfer.oldUnion E j) d p)).prod :=
    by
      generalize (m.dirs.filter special)=ds
      induction ds with
      | nil=>exact zero_le_one
      | cons d ds ih=>exact mul_nonneg (pos d) ih
  unfold HostThird.Data.masked
  split
  · rename_i hp
    rw [HostThird.actual_scaled,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) lw.prefactor.1)]
    have factor : 2*D.prefactor≤2:=by linarith only [lw.prefactor.2]
    have cap:=model_kernel_product E w lw p hp j
    exact (mul_le_mul factor cap (abs_nonneg _) (by norm_num)).trans_eq (by rw [pow_succ'];ring)
  · rw [abs_zero];positivity

end
end NoFourCircle.ThirdLayer.HostThirdSpread
