import NoFourOnACircleV3_3_HostThirdCharge

/-! # A quantitative reference mass bound on every actual host -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer FirstSource FirstDirections
open RootTestGeometry RootTestVariance JointPattern.Grid HostAxisMass SpecialRanks PaperScale
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem product_loss {ι : Type} (ds : List ι) (f : ι→ℚ) (b : ∀d∈ds,0≤f d ∧ f d≤1) :
    1-Nibble.product (ds.map f)≤(ds.map (fun d=>1-f d)).sum :=by
  have cap (ys : List ι) (good : ∀d∈ys,0≤f d ∧ f d≤1):0≤Nibble.product (ys.map f) ∧ Nibble.product (ys.map f)≤1 :=by
    induction ys with
    | nil=>exact ⟨zero_le_one,le_rfl⟩
    | cons d ys ih=>
      have u:=good d List.mem_cons_self;have v:=ih (fun d h=>good d (List.mem_cons_of_mem _ h))
      exact ⟨mul_nonneg u.1 v.1,(mul_le_mul u.2 v.2 v.1 zero_le_one).trans_eq (one_mul _)⟩
  induction ds with
  | nil=>simp [Nibble.product]
  | cons d ds ih=>
    have ok:=fun a (h:a∈ds)=>b a (List.mem_cons_of_mem _ h)
    have v:=ih ok;have u:=mul_nonneg (sub_nonneg.mpr (b d List.mem_cons_self).2) (sub_nonneg.mpr (cap ds ok).2)
    simp only [List.map_cons,Nibble.product,List.sum_cons];linarith only [v,u]

theorem reference_mass (D : Data) (win : Window D.n) (np : 0<D.n)
    (positive : 0<D.density) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1)
    (trial : ∀a,D.occupancy a≤1) :
    D.prefactor*D.density-20/D.H-32*D.H/D.n ≤
      (∑p∈(allowed D.n D.host).toFinset,D.reference (loc p) .free)/(D.n:ℚ)^2 := by
  let P := (allowed D.n D.host).toFinset
  let four : List Key := [.row,.column,.rising,.falling]
  let d := fun e=>loc (dir e)
  have norm (e:Key) : d e∈D.model.dirs ∧ special (d e)=true := by
    obtain ⟨i,hi⟩ := special_index D.n win.positiveR e
    have eq : direction (R D.n) i=d e := congrArg loc hi
    exact ⟨eq ▸ (show direction (R D.n) i∈D.model.dirs from List.get_mem (inventory (R D.n)) i),by cases e <;> rfl⟩
  have member (p) (hp:p∈P) : loc p∈D.sites :=
    List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩
  have each (p) (hp:p∈P) (e:Key) :=
    free_line_bounds D np hh aa bb trial (d e) (loc p) (norm e).1 (norm e).2 (member p hp)
  have cv (xs:List ℚ) : Nibble.product xs=xs.prod := by
    induction xs with
    | nil=>rfl
    | cons u us ih=>simp [Nibble.product,ih]
  have root (p) (hp:p∈P) : D.reference (loc p) .free=
      D.prefactor*Nibble.product (four.map (fun e=>D.model.freeResponse (d e) (loc p))) := by
    have eq := ((model_special_order D win.positiveR).map (fun b=>D.model.freeResponse b (loc p))).prod_eq
    rw [free_reference_prefactor D win np aa bb _ (member p hp),cv,cv]
    rw [eq]
    rfl
  have f := prefactor_and_mass D positive (density_bounds D).2
  have fp : 0≤D.prefactor := by linarith only [f.1]
  let loss := fun e p=>D.prefactor*lineLoss D (d e) (loc p)
  have site (p) (hp:p∈P) : D.prefactor-D.reference (loc p) .free ≤
      loss .row p+loss .column p+loss .rising p+loss .falling p+D.prefactor*(8*D.H/D.n) := by
    have prod := product_loss four (fun e=>D.model.freeResponse (d e) (loc p))
      (fun e _=>⟨(each p hp e).1,(each p hp e).2.1⟩)
    have sum : 1-Nibble.product (four.map (fun e=>D.model.freeResponse (d e) (loc p))) ≤
        lineLoss D (d .row) (loc p)+lineLoss D (d .column) (loc p)+
        lineLoss D (d .rising) (loc p)+lineLoss D (d .falling) (loc p)+8*D.H/D.n := by
      simp only [four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at prod ⊢
      linarith only [prod,(each p hp .row).2.2,(each p hp .column).2.2,
        (each p hp .rising).2.2,(each p hp .falling).2.2,
        show 8*D.H/(D.n:ℚ)=4*(2*D.H/D.n) by ring]
    rw [root p hp]
    convert mul_le_mul_of_nonneg_left sum fp using 1 <;> dsimp [loss] <;> ring
  have all := Finset.sum_le_sum site
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at all
  have charge e : (∑p∈P,loss e p)≤(D.n:ℚ)*directionExcess D e :=
    direction_charge D np positive win.positiveR hh aa bb trial e
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have n2 : (0:ℚ)<(D.n:ℚ)^2 := sq_pos_of_pos nr
  have pro := (div_le_iff₀ nr).mp (four_direction_excess D np positive win.positiveR hh aa bb)
  have scaled := mul_le_mul_of_nonneg_left pro nr.le
  have density : (P.card:ℚ)=D.density*(D.n:ℚ)^2 := by
    rw [Data.density,show P.card=(allowed D.n D.host).length from
      List.toFinset_card_of_nodup ((gridRows_nodup D.n 0 D.n).sublist List.filter_sublist)]
    field_simp
  have fr : D.prefactor*D.density≤1 :=
    (mul_le_mul f.2.1 (density_bounds D).2 (density_bounds D).1 zero_le_one).trans_eq (one_mul 1)
  have err : (P.card:ℚ)*(D.prefactor*(8*D.H/D.n))≤8*D.H*D.n := by
    rw [density]
    convert mul_le_mul_of_nonneg_right fr (show 0≤8*D.H*D.n by positivity) using 1 <;> field_simp
  have bound : (P.card:ℚ)*D.prefactor-(∑p∈P,D.reference (loc p) .free) ≤
      (20/D.H)*(D.n:ℚ)^2+32*D.H*D.n := by
    have norm : (D.n:ℚ)*((20/D.H+24*D.H/D.n)*D.n)=
        (20/D.H)*(D.n:ℚ)^2+24*D.H*D.n := by field_simp
    rw [norm] at scaled
    nlinarith only [all,charge .row,charge .column,charge .rising,charge .falling,scaled,err]
  apply (le_div_iff₀ n2).mpr
  rw [density] at bound
  have eq : (D.prefactor*D.density-20/D.H-32*D.H/D.n)*(D.n:ℚ)^2=
      D.density*(D.n:ℚ)^2*D.prefactor-(20/D.H)*(D.n:ℚ)^2-32*D.H*D.n := by field_simp
  rw [eq]
  linarith only [bound]

end
end NoFourCircle.HostThird
