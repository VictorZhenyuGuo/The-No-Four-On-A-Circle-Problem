import NoFourOnACircleV3_2_SpecialLineMean
import NoFourOnACircleV3_2_LoadNonnegative

/-! # Cancellation of all unforced ordinary directions in a resource load -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstLineGraph FirstDirections PaperScale
open RootTestGeometry AxisAssignments.AllLine FrozenLine MergedRootLines FixedOrder LineRecords
open scoped BigOperators
noncomputable section

def slotBase (m:Model) (p d:Site) := if special d then (1:ℚ) else m.freeResponse d p

private theorem prod (xs:List ℚ):Nibble.product xs=xs.prod:=by induction xs with | nil=>rfl | cons a xs ih=>simp [Nibble.product,ih]

theorem base_product {c n} (E : Construction c n) (p:Site) (hp:p∈grid n) :
    (model E).G p=∏d∈((model E).dirs).toFinset,slotBase (model E) p d :=by
  let m:=model E
  have id (ds:List Direction) : ((ds.filter (fun d=> !special d)).map (fun d=>m.freeResponse d p)).prod=(ds.map (slotBase m p)).prod:=by
    induction ds with
    | nil=>rfl
    | cons d ds ih=>cases g:special d <;> simp [g,slotBase,ih]
  rw [ordinary_G E p hp,prod,id];exact (List.prod_toFinset _ (show (model E).dirs.Nodup from Finset.nodup_toList _)).symm

theorem minimum_slot {c n} (E : Construction c n) (w:MomentPaperWindow E) (p d:Site) (hp:p∈grid n) (hd:d∈(model E).dirs) (sp:special d=false) (tag:Bool) :
    1/2≤1-referenceSlot E ⟨p,d,tag⟩ :=by
  have a:=(slot_bounds E w.first w.second p hp d hd sp tag).2
  have b:=(local_ordinary E p d hp hd sp).2.1;linarith only [a,b]

theorem base_bounds {c n} (E : Construction c n) (w:MomentPaperWindow E) (p d:Site) (hp:p∈grid n) (hd:d∈(model E).dirs) :
    let m:=model E; 0≤m.freeResponse d p ∧ m.freeResponse d p≤slotBase m p d ∧ 1/4≤slotBase m p d :=by
  intro m;cases sp:special d with
  | true=>have free:=free_line_bounds E w.first w.second w.trial d p hd sp hp
          simpa [slotBase,sp] using And.intro free.1 (And.intro free.2.1 (by norm_num : (1/4:ℚ)≤1))
  | false=>have eq:=ordinary_response_exact E p d hp hd sp
           have u:=minimum_slot E w p d hp hd sp false;have v:=minimum_slot E w p d hp hd sp true
           have cap:=mul_le_mul u v (by norm_num : (0:ℚ)≤1/2) (by linarith only [u])
           change m.freeResponse d p=_ at eq
           simp only [slotBase,sp,Bool.false_eq_true,if_false,eq,le_refl,true_and];constructor <;> linarith only [cap]

private theorem one_policy {c n} (E : Construction c n) (w:MomentPaperWindow E) (p d:Site) (hp:p∈grid n) (hd:d∈(model E).dirs)
    (v:ℚ) (nn:0≤v) (r:Policy) (form:(model E).reference p r=Nibble.product ((model E).dirs.map (fun x=>if x=d then v else (model E).freeResponse x p))/(2*(model E).G p)) :
    2*((model E).reference p r)*slotBase (model E) p d≤v :=by
  let m:=model E;let D:=m.dirs.toFinset;let B:=slotBase m p;let F b:=m.freeResponse b p
  let X:=D.erase d;have dm:d∈D:=List.mem_toFinset.mpr hd
  let g b:=if b=d then v else F b
  have eval : Nibble.product (m.dirs.map g)=v*(∏b∈X,F b) :=by
    rw [prod,←List.prod_toFinset _ (show m.dirs.Nodup from Finset.nodup_toList _),←Finset.mul_prod_erase D g dm]
    simp only [g,if_pos rfl];congr 1;apply Finset.prod_congr rfl;intro b hb;exact if_neg (Finset.mem_erase.mp hb).1
  have base:=base_product E p hp;change m.G p=∏b∈D,B b at base;rw [←Finset.mul_prod_erase D B dm] at base
  have cap:=Finset.prod_le_prod (s:=X) (f:=F) (g:=B)
    (fun b hb=>(base_bounds E w p b hp (List.mem_toFinset.mp (Finset.mem_erase.mp hb).2)).1)
    (fun b hb=>(base_bounds E w p b hp (List.mem_toFinset.mp (Finset.mem_erase.mp hb).2)).2.1)
  have den:=square_G_pos E w.first w.second p hp
  have non:0≤B d:=by have z:=(base_bounds E w p d hp hd).2.2;linarith only [z]
  rw [form,eval];change 2*(v*(∏b∈X,F b)/(2*m.G p))*B d≤v
  rw [mul_div_assoc',div_mul_eq_mul_div];apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℚ)<2) den)).mpr
  rw [base];nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap non) nn]

theorem fixed_policy {c n} (E : Construction c n) (w:MomentPaperWindow E) (p d:Site) (hp:p∈grid n) (hd:d∈(model E).dirs) (F:Record Site) :
    2*(model E).reference p (.fixed d F)*slotBase (model E) p d≤(model E).response d p F true none :=by
  apply one_policy E w p d hp hd _ (reference_response_nonnegative E w d p F none) _
  unfold Model.reference;congr 3;funext x;by_cases eq:x=d <;> simp [eq]

theorem partnered_policy {c n} (E : Construction c n) (w:MomentPaperWindow E) (p d:Site) (hp:p∈grid n) (hd:d∈(model E).dirs) (tag:Bool) (u:Site) :
    2*(model E).reference p (.partner d tag u)*slotBase (model E) p d≤(model E).partnerResponse d p tag u :=by
  apply one_policy E w p d hp hd _ (reference_partner_nonnegative E w d p hd tag u) _
  unfold Model.reference;congr 3;funext x;by_cases eq:x=d <;> simp [eq]

end
end NoFourCircle.ThirdLayer.SquareReference
