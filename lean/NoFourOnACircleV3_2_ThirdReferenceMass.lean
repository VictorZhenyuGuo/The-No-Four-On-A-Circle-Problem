import NoFourOnACircleV3_2_MassProjection

/-! # Mean available fractional mass over the full square -/
namespace NoFourCircle.SpecialProjection
open SpecialRanks RootTestGeometry RootTestVariance JointPattern.Grid PaperPattern.Rejection
open ThirdLayer ThirdLayer.SquareReference TwoColourPopulation ThirdLayer.TwoAxisRoots
open ThirdLayer.PopulationTransfer FirstSource FirstDirections FirstLineGraph PaperScale
open scoped BigOperators
noncomputable section

def listFour:List Key:=[.row,.column,.rising,.falling]

theorem special_order {c n} (E : Construction c n) : ((model E).dirs.filter special).Perm (listFour.map (fun e=>loc (dir e))) :=by
  let W:=listFour.map (fun e=>loc (dir e))
  have nd:((model E).dirs.filter special).Nodup:=(Finset.nodup_toList _).filter _
  have b:W.Nodup:=by decide
  apply (List.perm_ext_iff_of_nodup nd b).mpr;intro d
  constructor
  · intro hd
    obtain ⟨hm,sp⟩:=List.mem_filter.mp hd
    have mem:=Finset.mem_toList.mp hm
    have ht : FirstLineGraph.height d=1:=of_decide_eq_true sp
    have e:d∈FirstDirections.heavy 1:=Finset.mem_filter.mpr ⟨(mem_box ..).mpr ht.le,(Finset.mem_filter.mp mem).2⟩
    have one : FirstDirections.heavy 1=W.toFinset:=by decide
    exact List.mem_toFinset.mp (one ▸e)
  · intro h;obtain ⟨e,_,rfl⟩:=List.mem_map.mp h
    obtain ⟨i,ie⟩:=key_index E e
    exact List.mem_filter.mpr ⟨(congrArg loc ie) ▸ List.get_mem (inventory (R n)) i,by cases e <;> rfl⟩

theorem square_card (n : ℕ) : (grid n).card=n^2:=by
  have injective : Function.Injective (fun v:ℕ=>(v:ℤ)):=Int.ofNat_injective
  let V:Finset ℤ:=(Finset.range n).image (fun j:ℕ=>(j:ℤ))
  change (V ×ˢ V).card=n^2
  have card:V.card=n:=by dsimp [V];rw[Finset.card_image_of_injective _ injective,Finset.card_range]
  rw [Finset.card_product,card,pow_two]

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

/-- Section 6 with the diagonal-root error retained. The full-square finite
normalized mass is at least 1/2−43/(12H)−32H/n. -/
theorem square_reference_mass {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1)
    (trial:∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) :
    1/2-43/(12*E.H)-32*E.H/n≤(∑p∈grid n,(model E).reference p .free)/(n:ℚ)^2 :=by
  let m:=model E
  let d:=fun e=>loc (dir e)
  have norm (e:Key) : d e∈m.dirs ∧ special (d e)=true:=by
    obtain ⟨i,hi⟩:=key_index E e
    have hh:direction (R n) i=d e:=congrArg loc hi
    exact ⟨hh ▸ (show direction (R n) i∈m.dirs from List.get_mem (inventory (R n)) i),by cases e <;>rfl⟩
  have each (p:Site) (hp:p∈grid n) (e:Key):=free_line_bounds E α β trial (d e) p (norm e).1 (norm e).2 hp
  have cv (xs:List ℚ):Nibble.product xs=xs.prod:=by induction xs with | nil=>rfl | cons u us ih=> simp [Nibble.product,ih]
  have exactRoot (p:Site) (hp:p∈grid n):2*m.reference p .free=Nibble.product (listFour.map (fun e=>m.freeResponse (d e) p)):=by
    have eq:=((special_order E).map (fun b=>m.freeResponse b p)).prod_eq
    change ((m.dirs.filter special).map (fun b=>m.freeResponse b p)).prod = ((listFour.map d).map (fun b=>m.freeResponse b p)).prod at eq
    rw [List.map_map] at eq
    rw [free_ordinary_cancel E α β p hp,cv,cv]
    change 2*(((m.dirs.filter special).map (fun b=>m.freeResponse b p)).prod/2)=_
    rw [eq];ring_nf;rfl
  let l e p:=lineLoss E (d e) p
  have site (p:Site) (hp:p∈grid n):1-2*m.reference p .free≤l .row p+l .column p+l .rising p+l .falling p+8*E.H/n:=by
    rw [exactRoot p hp];have prod:=product_loss listFour (fun e=>m.freeResponse (d e) p) (fun e _=>⟨(each p hp e).1,(each p hp e).2.1⟩)
    simp only [listFour,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at prod ⊢
    dsimp only [l,m] at prod ⊢
    linarith only [prod,(each p hp .row).2.2,(each p hp .column).2.2,(each p hp .rising).2.2,(each p hp .falling).2.2,
      show 8*E.H/(n:ℚ)=4*(2*E.H/n) by ring]
  have all:=Finset.sum_le_sum site;have cg:(grid n).card=(n:ℕ)^2:=square_card n
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,cg,Nat.cast_pow,mul_one,←Finset.mul_sum] at all
  have h (e:Key): (∑p∈grid n,l e p)≤(n:ℚ)*excess E e:=direction_charge E α β trial e
  have n0:(0:ℚ)<n:=by exact_mod_cast E.positive
  have pro:= (div_le_iff₀ (show (0:ℚ)<2*n by positivity)).mp (square_projection_loss E α β)
  have scaled:=mul_le_mul_of_nonneg_left pro n0.le
  have a:(n:ℚ)^2*(8*E.H/n)=8*E.H*n:=by field_simp
  have b:(n:ℚ)^2*(32*E.H/n)=32*E.H*n:=by field_simp
  have c:(n:ℚ)*( (43/(12*E.H)+28*E.H/n)*(2*n))=2*(43/(12*E.H))*(n:ℚ)^2+56*E.H*n:=by field_simp;ring
  apply (le_div_iff₀ (sq_pos_of_pos n0)).mpr
  rw [c] at scaled;rw [a] at all
  nlinarith only [all,h .row,h .column,h .rising,h .falling,scaled,b]

end
end NoFourCircle.SpecialProjection
