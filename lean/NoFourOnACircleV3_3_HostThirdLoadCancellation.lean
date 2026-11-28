import NoFourOnACircleV3_3_HostThirdLoadDensity
import NoFourOnACircleV3_3_HostThirdCap
import NoFourOnACircleV3_2_LoadCancellation

/-! # Ordinary cancellation in actual host reference loads -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale LineRecords
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure LoadWindow (D : Data) : Prop where
  window : Window D.n
  large : 10≤D.n
  density : 0<D.density
  width : 2<D.H
  first : 0≤D.α ∧ D.α≤1
  second : 0≤D.β ∧ D.β≤1
  trial : ∀ a,D.occupancy a≤1

theorem LoadWindow.positive {D : Data} (w : LoadWindow D) : 0<D.n := by have h:=w.large;omega

theorem LoadWindow.prefactor {D : Data} (w : LoadWindow D) : 0≤D.prefactor ∧ D.prefactor≤1 := by
  have h:=prefactor_and_mass D w.density (density_bounds D).2
  exact ⟨by linarith only [h.1],h.2.1⟩

private theorem product_nonnegative (xs : List ℚ) (nn : ∀x∈xs,0≤x) : 0≤Nibble.product xs := by
  induction xs with
  | nil=>exact zero_le_one
  | cons a xs ih=>exact mul_nonneg (nn a List.mem_cons_self) (ih (fun b hb=>nn b (List.mem_cons_of_mem _ hb)))

theorem reference_response_nonnegative (D : Data) (w : LoadWindow D) (d p : Site)
    (F : Record Site) (tag : Option Bool) : 0≤D.model.response d p F true tag := by
  have comp (a) : 0≤D.model.compensate a := by
    apply div_nonneg zero_le_one
    exact (sub_nonneg.mpr (w.trial a)).trans (le_max_left ..)
  unfold Model.response
  apply mul_nonneg
  · split
    · apply div_nonneg _ (Nat.cast_nonneg _)
      exact total_nonnegative _ _ (fun u _=>(model_kernel_bounds D w.width d p u.2).1)
    · exact zero_le_one
  · apply product_nonnegative
    intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    apply mul_nonneg
    · split
      · exact comp _
      · exact zero_le_one
    · split
      · exact sub_nonneg.mpr (w.trial _)
      · exact zero_le_one

private theorem average_nonnegative {α : Type} (ys : List α) (g : α→ℚ) (h : ∀u,0≤g u) : 0≤average ys g :=
  div_nonneg (total_nonnegative ys g (fun u _=>h u)) (Nat.cast_nonneg _)

private theorem rate_bounds (a l : ℚ) (A : 0≤a ∧ a≤1) (L : 0≤l ∧ l≤1) : 0≤a*l ∧ 0≤1-a*l :=
  ⟨mul_nonneg A.1 L.1,sub_nonneg.mpr ((mul_le_mul A.2 L.2 L.1 zero_le_one).trans_eq (one_mul _))⟩

theorem reference_partner_nonnegative (D : Data) (w : LoadWindow D) (d p : Site)
    (hd : d∈D.model.dirs) (tag : Bool) (u : Site) : 0≤D.model.partnerResponse d p tag u := by
  have rate:=rate_bounds (if tag then D.α else D.β) _ (by split;exact w.first;exact w.second)
    (model_lambda D w.positive d p hd)
  exact add_nonneg (mul_nonneg rate.2 (reference_response_nonnegative D w ..))
    (mul_nonneg rate.1 (average_nonnegative _ _ (fun v=>mul_nonneg (model_kernel_bounds D w.width d u v).1
      (reference_response_nonnegative D w ..))))

theorem reference_slot_bounds (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) :
    0≤referenceSlot D ⟨p,d,tag⟩ ∧ referenceSlot D ⟨p,d,tag⟩≤ordinaryDensity D.model d p := by
  have dn := (local_ordinary D w.window w.positive p d hp hd sp).1
  have ab0 := mul_nonneg w.first.1 w.second.1
  have ab1 : D.α*D.β≤1 := (mul_le_mul w.first.2 w.second.2 w.second.1 zero_le_one).trans_eq (one_mul _)
  have rate : 0≤(if tag then D.β else D.α) ∧ (if tag then D.β else D.α)≤1 := by
    cases tag <;> first | exact w.first | exact w.second
  have cn := mul_nonneg rate.1 ab0
  have c1 : (if tag then D.β else D.α)*(D.α*D.β)≤1 :=
    (mul_le_mul rate.2 ab1 ab0 zero_le_one).trans_eq (one_mul _)
  exact ⟨mul_nonneg cn dn,mul_le_of_le_one_left dn c1⟩

theorem minimum_slot (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) :
    3/4≤1-referenceSlot D ⟨p,d,tag⟩ := by
  have a := (reference_slot_bounds D w p d hp hd sp tag).2
  have b := ordinary_density_quarter D w.large d p hp hd sp
  linarith only [a,b]

theorem base_bounds (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) :
    0≤D.model.freeResponse d p ∧ D.model.freeResponse d p≤slotBase D.model p d ∧
      1/2≤slotBase D.model p d := by
  cases sp : special d with
  | true=>
    have free:=free_line_bounds D w.positive w.width w.first w.second w.trial d p hd sp hp
    simpa only [slotBase,sp,if_true] using And.intro free.1 (And.intro free.2.1 (by norm_num : (1/2:ℚ)≤1))
  | false=>
    have eq:=ordinary_response_exact D w.positive w.window.positiveR p d hp hd sp
    have u:=minimum_slot D w p d hp hd sp false
    have v:=minimum_slot D w p d hp hd sp true
    have cap:=mul_le_mul u v (by norm_num : (0:ℚ)≤3/4) (by linarith only [u])
    simp only [slotBase,sp,Bool.false_eq_true,if_false,eq,le_refl,true_and]
    constructor <;> linarith only [cap]

theorem base_product (D : Data) (w : LoadWindow D) (p : Site) (hp : p∈D.sites) :
    D.model.G p=∏d∈D.model.dirs.toFinset,slotBase D.model p d := by
  have cv (xs : List ℚ) : Nibble.product xs=xs.prod := by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>simp [Nibble.product,ih]
  have id (ds : List Direction) : ((ds.filter (fun d=> !special d)).map (fun d=>D.model.freeResponse d p)).prod=
      (ds.map (slotBase D.model p)).prod := by
    induction ds with
    | nil=>rfl
    | cons d ds ih=>cases g:special d <;> simp [g,slotBase,ih]
  rw [ordinary_G D w.positive w.window.positiveR p hp,cv,id]
  exact (List.prod_toFinset _ (show D.model.dirs.Nodup from Finset.nodup_toList _)).symm

private theorem one_policy (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (v : ℚ) (nn : 0≤v) (r : Policy)
    (form : D.model.reference p r=Nibble.product (D.model.dirs.map (fun x=>if x=d then v else D.model.freeResponse x p))/(2*D.model.G p)) :
    D.reference p r*slotBase D.model p d≤D.prefactor*v := by
  let m:=D.model
  let V:=m.dirs.toFinset
  let B:=slotBase m p
  let F b:=m.freeResponse b p
  let X:=V.erase d
  have dm : d∈V := List.mem_toFinset.mpr hd
  let g b:=if b=d then v else F b
  have cv (xs : List ℚ) : Nibble.product xs=xs.prod := by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>simp [Nibble.product,ih]
  have eval : Nibble.product (m.dirs.map g)=v*(∏b∈X,F b) := by
    rw [cv,←List.prod_toFinset _ (show m.dirs.Nodup from Finset.nodup_toList _),←Finset.mul_prod_erase V g dm]
    simp only [g,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    exact if_neg (Finset.mem_erase.mp hb).1
  have base:=base_product D w p hp
  change m.G p=∏b∈V,B b at base
  rw [←Finset.mul_prod_erase V B dm] at base
  have cap:=Finset.prod_le_prod (s:=X) (f:=F) (g:=B)
    (fun b hb=>(base_bounds D w p b hp (List.mem_toFinset.mp (Finset.mem_erase.mp hb).2)).1)
    (fun b hb=>(base_bounds D w p b hp (List.mem_toFinset.mp (Finset.mem_erase.mp hb).2)).2.1)
  have den:=model_G_positive D w.window w.positive w.first w.second p hp
  have non : 0≤B d := by have z:=(base_bounds D w p d hp hd).2.2;linarith only [z]
  have raw : 2*D.model.reference p r*B d≤v := by
    rw [form,eval]
    rw [mul_div_assoc',div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℚ)<2) den)).mpr
    rw [base]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap non) nn]
  have scaled := mul_le_mul_of_nonneg_left raw w.prefactor.1
  dsimp only [Data.reference]
  nlinarith only [scaled]

theorem fixed_policy (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (F : Record Site) :
    D.reference p (.fixed d F)*slotBase D.model p d≤D.prefactor*D.model.response d p F true none := by
  apply one_policy D w p d hp hd _ (reference_response_nonnegative D w d p F none) _
  unfold Model.reference
  congr 3
  funext x
  by_cases eq:x=d <;> simp [eq]

theorem partnered_policy (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (tag : Bool) (u : Site) :
    D.reference p (.partner d tag u)*slotBase D.model p d≤D.prefactor*D.model.partnerResponse d p tag u := by
  apply one_policy D w p d hp hd _ (reference_partner_nonnegative D w d p hd tag u) _
  unfold Model.reference
  congr 3
  funext x
  by_cases eq:x=d <;> simp [eq]

end
end NoFourCircle.HostThird
