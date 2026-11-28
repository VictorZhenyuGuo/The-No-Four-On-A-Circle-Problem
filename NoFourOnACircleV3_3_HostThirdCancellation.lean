import NoFourOnACircleV3_3_HostThirdOrdinary

/-! # Cancellation of the ordinary product at every actual host root -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SpecialRanks
noncomputable section
attribute [local instance] Classical.propDecidable

theorem ordinary_G (D : Data) (np : 0 < D.n) (rp : 1 ≤ R D.n) (p : ThirdLayer.Site) (hp : p∈D.sites) :
    let m:=D.model
    m.G p=Nibble.product ((m.dirs.filter (fun d=> !special d)).map (fun d=>m.freeResponse d p)) := by
  intro m
  let g (d : Direction):=(1-m.first^2*m.second*ordinaryDensity m d p)*(1-m.first*m.second^2*ordinaryDensity m d p)
  have one (d) (hd : d∈m.dirs) (sp : special d=false) : m.freeResponse d p=g d := by
    rw [ordinary_response_exact D np rp p d hp hd sp]
    dsimp only [referenceSlot,g]
    change (1-D.α*(D.α*D.β)*ordinaryDensity m d p)*(1-D.β*(D.α*D.β)*ordinaryDensity m d p)=
      (1-D.α^2*D.β*ordinaryDensity m d p)*(1-D.α*D.β^2*ordinaryDensity m d p)
    ring
  have split (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      Nibble.product (ds.map (fun d=>if special d then 1 else g d))=
        Nibble.product ((ds.filter (fun d=> !special d)).map (fun d=>m.freeResponse d p)) := by
    induction ds with
    | nil=>rfl
    | cons d ds ih=>
      have tail:=ih (fun y hy=>sub y (List.mem_cons_of_mem _ hy))
      cases s:special d with
      | true=>simp only [List.map_cons,Nibble.product,List.filter_cons,s,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,one_mul];exact tail
      | false=>simp only [List.map_cons,Nibble.product,List.filter_cons,s,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,one (d) (sub _ List.mem_cons_self) s,tail]
  exact split m.dirs (fun _ h=>h)

/-- Every ordinary direction cancels exactly at every individual free root;
the four distinguished directions are the only remaining factors. -/
theorem free_ordinary_cancel (D : Data) (win : Window D.n) (np : 0 < D.n) (α : 0≤D.α ∧ D.α≤1) (β : 0≤D.β ∧ D.β≤1)
    (p : ThirdLayer.Site) (hp : p∈D.sites) :
    let m:=D.model
    m.reference p .free=Nibble.product ((m.dirs.filter special).map (fun d=>m.freeResponse d p))/2 := by
  intro m
  let f:=fun d=>m.freeResponse d p
  have sep (ds : List Direction) : Nibble.product (ds.map f)=
      Nibble.product ((ds.filter special).map f)*Nibble.product ((ds.filter (fun d=> !special d)).map f) := by
    induction ds with
    | nil=>simp [Nibble.product]
    | cons d ds ih=>
      cases s : special d <;> simp only [List.map_cons,Nibble.product,List.filter_cons,s,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,ih] <;> ring
  have nz : m.G p≠0:=(model_G_positive D win np α β p hp).ne'
  change Nibble.product (m.dirs.map f)/(2*m.G p)=_
  rw [sep,←ordinary_G D np win.positiveR p hp]
  field_simp
  exact mul_comm _ _
theorem free_reference_prefactor (D : Data) (win : Window D.n) (np : 0 < D.n)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1)
    (p : ThirdLayer.Site) (hp : p∈D.sites) :
    D.reference p .free = D.prefactor *
      Nibble.product ((D.model.dirs.filter special).map (fun d => D.model.freeResponse d p)) := by
  unfold Data.reference
  rw [free_ordinary_cancel D win np aa bb p hp]
  ring

theorem model_special_order (D : Data) (rp : 1 ≤ R D.n) :
    (D.model.dirs.filter special).Perm
      (([.row,.column,.rising,.falling] : List Key).map (fun e => loc (dir e))) := by
  let W := ([.row,.column,.rising,.falling] : List Key).map (fun e => loc (dir e))
  have nd : (D.model.dirs.filter special).Nodup := (Finset.nodup_toList _).filter _
  have b : W.Nodup := by decide
  apply (List.perm_ext_iff_of_nodup nd b).mpr
  intro d
  constructor
  · intro hd
    obtain ⟨hm,sp⟩ := List.mem_filter.mp hd
    have mem := Finset.mem_toList.mp hm
    have ht : height d=1 := of_decide_eq_true sp
    have e : d ∈ FirstDirections.heavy 1 := Finset.mem_filter.mpr
      ⟨(mem_box ..).mpr ht.le, (Finset.mem_filter.mp mem).2⟩
    have one : FirstDirections.heavy 1=W.toFinset := by decide
    exact List.mem_toFinset.mp (one ▸ e)
  · intro h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,ie⟩ := special_index D.n rp e
    exact List.mem_filter.mpr ⟨(congrArg loc ie) ▸ List.get_mem (inventory (R D.n)) i,
      by cases e <;> rfl⟩

end
end NoFourCircle.HostThird
