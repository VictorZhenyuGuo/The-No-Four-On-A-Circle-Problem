import NoFourOnACircleV3_2_OrdinaryTableProduct

/-! # Factoring an extensive independent product with one geometric slot used twice -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem right_pivot_off {r} (p q : Site) (pq : p≠q) (b : Index r) (on : aligned (direction r b) p q=true)
    (U V : Finset (Index r)) (i : V) (other : i.val≠b) :
    pivot p q U (secondSlot p q U V i).val=q :=by
  apply if_neg;intro member'
  have eq:=((member p U _).mp member').2
  exact other (along_unique pq ((intercept_iff ..).mp (congrArg Prod.snd eq)) on)

theorem paired_line_product {α : Type*} [CommMonoid α] {r} (p q : Site) (pq : p≠q) (b : Index r)
    (on : aligned (direction r b) p q=true) (U V : Finset (Index r)) (bu : b∈U) (bv : b∈V)
    (g : Slots p q U V→α) (ρ : α) (l f : Index r→α)
    (main : g (firstSlot p q U V ⟨b,bu⟩)=ρ*(l b*f b))
    (left : ∀i : U,i.val≠b→g (firstSlot p q U V i)=l i.val)
    (right : ∀i : V,i.val≠b→g (secondSlot p q U V i)=f i.val) :
    (∏k,g k)=ρ*((∏i∈U,l i)*(∏i∈V,f i)) :=by
  let W (k : Key r):=if h:k∈merged p q U V then g ⟨k,h⟩ else 1
  have eq : (∏k,g k)=∏k∈merged p q U V,W k:=by
    rw [←Finset.prod_coe_sort (merged p q U V) W];apply Finset.prod_congr rfl;intro k _;simp [W,k.prop]
  rw [eq,line_product p q pq b on U V bu]
  have head (i : Index r) (hi : i∈U) : W (key p i)=(if i=b then ρ*f b else 1)*l i :=by
    have eqW : W (key p i)=g (firstSlot p q U V ⟨i,hi⟩):=dif_pos (firstSlot p q U V ⟨i,hi⟩).prop
    by_cases h:i=b
    · subst i;rw [eqW,main,if_pos rfl];ac_rfl
    · rw [eqW,left ⟨i,hi⟩ h,if_neg h,one_mul]
  have tail (i : Index r) (hi : i∈V.erase b) : W (key q i)=f i:=by
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hi
    exact (dif_pos (secondSlot p q U V ⟨i,mem⟩).prop).trans (right ⟨i,mem⟩ ne)
  rw [Finset.prod_congr rfl head,Finset.prod_congr rfl tail,Finset.prod_mul_distrib,
    Finset.prod_ite_eq_of_mem' U b (fun _=>ρ*f b) bu,←Finset.mul_prod_erase V f bv]
  ac_rfl

end
end NoFourCircle.ThirdLayer.MergedRootLines
