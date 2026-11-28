import NoFourOnACircleV3_2_ReferenceProduct
/-! # Exact cancellation of all ordinary directions at a free square root -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

theorem square_G_lower {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) : 1≤(model E).G p*(2:ℚ)^512 := by
  apply (ordinary_denominator_lower (model E) p 64 α β ?_ (ordinary_sum E p hp)).1
  intro d hd hs;have z:=local_ordinary E p d hp hd hs;exact ⟨z.1,z.2.1⟩

theorem square_G_pos {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) : 0<(model E).G p := by
  have low:=square_G_lower E α β p hp
  exact pos_of_mul_pos_left (zero_lt_one.trans_le low) (by positivity)

theorem ordinary_G {c n} (E : Construction c n) (p : ThirdLayer.Site) (hp : p∈grid n) :
    let m:=model E
    m.G p=Nibble.product ((m.dirs.filter (fun d=> !special d)).map (fun d=>m.freeResponse d p)) := by
  intro m
  let g (d : Direction):=(1-m.first^2*m.second*ordinaryDensity m d p)*(1-m.first*m.second^2*ordinaryDensity m d p)
  have one (d) (hd : d∈m.dirs) (sp : special d=false) : m.freeResponse d p=g d := by
    rw [ordinary_response_exact E p d hp hd sp]
    dsimp only [referenceSlot,g]
    change (1-E.α*(E.α*E.β)*ordinaryDensity m d p)*(1-E.β*(E.α*E.β)*ordinaryDensity m d p)=
      (1-E.α^2*E.β*ordinaryDensity m d p)*(1-E.α*E.β^2*ordinaryDensity m d p)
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
theorem free_ordinary_cancel {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) :
    let m:=model E
    m.reference p .free=Nibble.product ((m.dirs.filter special).map (fun d=>m.freeResponse d p))/2 := by
  intro m
  let f:=fun d=>m.freeResponse d p
  have sep (ds : List Direction) : Nibble.product (ds.map f)=
      Nibble.product ((ds.filter special).map f)*Nibble.product ((ds.filter (fun d=> !special d)).map f) := by
    induction ds with
    | nil=>simp [Nibble.product]
    | cons d ds ih=>
      cases s : special d <;> simp only [List.map_cons,Nibble.product,List.filter_cons,s,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,ih] <;> ring
  have nz : m.G p≠0:=(square_G_pos E α β p hp).ne'
  change Nibble.product (m.dirs.map f)/(2*m.G p)=_
  rw [sep,←ordinary_G E p hp]
  field_simp
  exact mul_comm _ _
end
end NoFourCircle.ThirdLayer.SquareReference
