import NoFourOnACircleV3_2_LoadCancellation
import NoFourOnACircleV3_2_FrozenReferenceSlot

/-! # Section 6 line capacities for complete records on the actual square -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstLineGraph FirstDirections PaperScale
open RootTestGeometry AxisAssignments.AllLine FrozenLine MergedRootLines FixedOrder LineRecords LineMarkCalculus
open scoped BigOperators
noncomputable section

theorem ordinary_height' {r : ℕ} {d : Direction} (mem:d∈inventory r) (hs:special d=false):2≤height d:=by
  have fw:=(Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.1
  have nz : 0<height d:=by by_contra! bad;have x:d.1=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega);have y:d.2=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega);simp [forward,x,y] at fw
  have one: height d≠1:=of_decide_eq_false hs;omega

private theorem line_length {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) (_h:0<height d) :
    ((model E).line d p).length*(height d)≤n+height d :=by
  let L:=(model E).line d p
  by_cases empty:L=[]
  · change L.length*height d≤_;simp [empty]
  · obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil L empty
    have hr:=List.mem_filter.mp hy
    have gy:=Finset.mem_toList.mp hr.1
    have eq:=same_reference_line E d p y hr.2
    let V:=(model E).line d y
    have nd:V.Nodup:=(grid n).nodup_toList.filter _
    have yp:y∈V:=List.mem_filter.mpr ⟨Finset.mem_toList.mpr gy,by simp [aligned]⟩
    have a:(prunedLine n d y).toFinset=V.toFinset.erase y:=by ext u;simp [V,prunedLine,Model.line,model,and_comm,and_assoc]
    have nd':(prunedLine n d y).Nodup:=nd.filter _
    have add : V.length=(prunedLine n d y).length+1:=by
      rw [←List.toFinset_card_of_nodup nd,←List.toFinset_card_of_nodup nd',a];exact (Finset.card_erase_add_one (List.mem_toFinset.mpr yp)).symm
    rw [eq];change V.length*height d≤_;rw [add,Nat.add_mul,one_mul];exact Nat.add_le_add_right (pruned_length d y gy (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).2.2) _

private theorem line_support {c n} (E : Construction c n) (d p : Site) :
    ((model E).line d p).toFinset=(grid n).filter (fun x=>aligned d p x=true) := by ext;simp [Model.line,model]

private theorem ideal_line {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) (F:Record Site)
    (sf:supportedRecord ((grid n).filter (fun x=>aligned d p x=true)) F) :
    ∑x∈((model E).line d p).toFinset,response ((model E).K d x) F=(((model E).line d p).length:ℚ) :=by
  let L:=(model E).line d p
  have nd:L.Nodup:=(grid n).nodup_toList.filter _
  rw [←line_support E d p] at sf
  have col (v:Site) (hv:v∈L.toFinset) : ∑x∈L.toFinset,(model E).K d x v=(L.length:ℚ) := by
    have h:average L (fun x=>(model E).K d x v)=1:=(stochastic E d p hd (List.mem_toFinset.mp hv)).2
    rw [avg_fin L nd] at h;simpa using (div_eq_iff (by exact_mod_cast (List.length_pos_of_mem (List.mem_toFinset.mp hv)).ne' : (L.length:ℚ)≠0)).mp h
  cases F with
  | empty=>simp [response];exact List.toFinset_card_of_nodup nd
  | first u=>exact col u (sf.1 _ rfl)
  | second u=>exact col u (sf.2 _ rfl)
  | both u v=>change (∑x∈L.toFinset,((model E).K d x u+(model E).K d x v)/2)=_;simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,col u (sf.1 _ rfl),col v (sf.2 _ rfl)];ring

private theorem ordinary_unit (m : Model) (d p:Site) (sp:special d=false) (trial:∀a,0≤m.occupancy a ∧ m.occupancy a≤1) (F:Record Site) : m.response d p F true none≤1:=by
  let g (u:Bool×Site):=1-m.occupancy (ProbeGraph.axisOf p u.2)
  have prod (xs:List (Bool×Site)):0≤Nibble.product (xs.map g) ∧ Nibble.product (xs.map g)≤1:=by
    induction xs with
    | nil=>exact ⟨zero_le_one,le_rfl⟩
    | cons u xs ih=>
      have b:=trial (ProbeGraph.axisOf p u.2)
      have g0:0≤g u:=sub_nonneg.mpr b.2
      have g1:g u≤1:=by dsimp [g];linarith only [b.1]
      exact ⟨mul_nonneg g0 ih.1,(mul_le_mul g1 ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩
  unfold Model.response;simp only [sp,Bool.false_and,Bool.false_eq_true,if_false,one_mul,Bool.true_and,decide_eq_true_eq];exact (prod _).2

/-- A frozen special line uses at most λ/2. For any other heading the
extra two missing ordinary factors cost at most four. -/
theorem line_capacity {c n} (E : Construction c n) (w:MomentPaperWindow E) (d p : Site) (hd:d∈(model E).dirs)
    (F:Record Site) (sf:supportedRecord ((grid n).filter (fun x=>aligned d p x=true)) F) :
    (model E).lineReference d p F≤min 1 (4/(height d:ℚ))+2/(n:ℚ) :=by
  let m:=model E;let L:=m.line d p
  have nd:L.Nodup:=(grid n).nodup_toList.filter _
  have np:(0:ℚ)<n:=by exact_mod_cast E.positive
  have site (x) (hx:x∈L.toFinset):x∈grid n:=Finset.mem_toList.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  let f x:=m.reference x (.fixed d F)
  change FractionalClipping.total L f/n≤_;change (L.map f).sum/n≤_;rw [←List.sum_toFinset _ nd]
  cases sp:special d with
  | true=>
    have ht:height d=1:=of_decide_eq_true sp
    have per (x) (hx:x∈L.toFinset):2*f x≤response (m.K d x) F:=by
      have q:=fixed_policy E w x d (site x hx) hd F;have v:=(unforced_bounds E w.trial d x sp (site x hx) F).2.1
      simpa [m,f,slotBase,sp] using (q.trans v)
    have sum:=Finset.sum_le_sum per;rw [←Finset.mul_sum,ideal_line E d p hd F sf] at sum
    have ll:= (lambda_range E d p hd).2;change (L.length:ℚ)/n≤1 at ll;have g:=(div_le_one np).mp ll
    rw [ht];norm_num;apply (div_le_iff₀ np).mpr
    have a:(1+2/(n:ℚ))*n=n+2:=by field_simp
    rw [a];linarith only [sum,g,np]
  | false=>
    have ht:=ordinary_height' hd sp
    have h0:(0:ℚ)<height d:=by exact_mod_cast (by omega : 0<height d)
    have per (x) (hx:x∈L.toFinset):f x≤2:=by
      have q:=fixed_policy E w x d (site x hx) hd F;have v:=ordinary_unit m d x sp w.trial F
      have nn:=reference_nonnegative E w x (site x hx) (.fixed d F)
      have g:=(base_bounds E w x d (site x hx) hd).2.2
      have paid:=mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num : (0:ℚ)≤2) nn)
      dsimp only [f,m] at *;linarith only [q,v,paid]
    have sum:=Finset.sum_le_sum per;rw [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup nd] at sum
    have ls:(L.length:ℚ)*(height d:ℚ)≤n+(height d:ℚ):=by exact_mod_cast line_length E d p hd (by omega)
    have len:(L.length:ℚ)≤n/(height d:ℚ)+1:=((le_div_iff₀ h0).mpr ls).trans_eq (show ((n:ℚ)+height d)/height d=n/height d+1 by field_simp)
    have lead:2/(height d:ℚ)≤min 1 (4/(height d:ℚ)):=le_min ((div_le_one h0).mpr (by exact_mod_cast ht)) (div_le_div_of_nonneg_right (by norm_num) h0.le)
    apply (le_trans _ (add_le_add lead (le_refl (2/(n:ℚ)))))
    apply (div_le_iff₀ np).mpr
    have eq:(2/(height d:ℚ)+2/(n:ℚ))*n=2*((n:ℚ)/height d+1):=by field_simp
    rw [eq];linarith only [sum,len]

end
end NoFourCircle.ThirdLayer.SquareReference
