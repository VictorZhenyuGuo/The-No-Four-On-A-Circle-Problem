import NoFourOnACircleV3_2_GeometryPool

namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LineExceptions
open ThirdLayer
noncomputable section
attribute [local instance] Classical.propDecidable

def pack {n : ℕ} (T : Finset ThirdLayer.Site) (h : ℕ) (lo : 1≤h) (hi : h≤4) (s : Finset (Finset ThirdLayer.Site))
    (bound : s.card≤n^(h-1)) : Family n T where
  grade:=h
  low:=lo
  high:=hi
  witnesses:=s.filter (fun v=>Disjoint T v ∧ v.card=h)
  proper:=fun _ hv=>(Finset.mem_filter.mp hv).2
  bound:=(Finset.card_filter_le ..).trans bound

def empty (n : ℕ) (T : Finset ThirdLayer.Site) : Family n T:=pack T 1 (by decide) (by decide) ∅ (by simp)

abbrev supp {ι : Type*} {n} (r : ι→Demand n) (i : ι) :=line n (r i).d (r i).p

def transverse {ι : Type*} {n} (r : ι→Demand n) (i j : ι) := (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0

theorem cross_count {ι : Type*} {n} (r : ι→Demand n) (i j : ι) (tr : transverse r i j) : (supp r i∩supp r j).card≤1:=by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  have on {i} {x} (h : x∈supp r i) : parallel (r i).d (r i).p x :=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  exact line_intersection_unique tr (on (Finset.mem_inter.mp hx).1) (on (Finset.mem_inter.mp hy).1)
    (on (Finset.mem_inter.mp hx).2) (on (Finset.mem_inter.mp hy).2)

def crossing {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) : Family n (desired r):=
  if h : transverse r i j then pack _ 1 (by decide) (by decide) ((supp r i∩supp r j).image (fun z=>{loc z}))
    (by simpa using Finset.card_image_le.trans (cross_count r i j h))
  else empty _ _

theorem cross_in {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) (tr : transverse r i j) (x : GridPoint)
    (ix : x∈supp r i) (jx : x∈supp r j) (f : loc x∉desired r) : {loc x}∈(crossing r i j).witnesses:=by
  unfold crossing;rw [dif_pos tr];apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨ix,jx⟩),by simpa using f,by simp⟩

def pinned {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i : ι) (t d : Site) : Family n (desired r):=
  if ok : properPin (carrier (r i) (nz i)) t d then pack _ 1 (by decide) (by decide)
    ((pins n (carrier (r i) (nz i)) t d).image (fun z=>{z}))
    (by simpa using Finset.card_image_le.trans (pin_count _ _ _ _ ok))
  else empty _ _

theorem pin_in {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i : ι) (t d z : Site) (ok : properPin (carrier (r i) (nz i)) t d)
    (on : z∈sites n (carrier (r i) (nz i))) (h : aligned d t z=true) (f : z∉desired r) :
    {z}∈(pinned r nz i t d).witnesses:=by
  unfold pinned;rw [dif_pos ok];apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨on,h⟩),by simpa using f,by simp⟩

def joined {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i j : ι) (d : Site) : Family n (desired r):=
  if ok : proper (carrier (r i) (nz i)) (carrier (r j) (nz j)) d then pack _ 2 (by decide) (by decide)
    ((pairs n (carrier (r i) (nz i)) (carrier (r j) (nz j)) d).image (fun z=>{z.1,z.2}))
    (by simpa using Finset.card_image_le.trans (alignment_count _ _ _ _ ok))
  else empty _ _

theorem joined_in {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i j : ι) (d x y : Site) (ok : proper (carrier (r i) (nz i)) (carrier (r j) (nz j)) d)
    (on : x∈sites n (carrier (r i) (nz i))) (on' : y∈sites n (carrier (r j) (nz j))) (xy : x≠y)
    (h : aligned d x y=true) (f : x∉desired r) (g : y∉desired r) : {x,y}∈(joined r nz i j d).witnesses:=by
  unfold joined;rw [dif_pos ok];apply Finset.mem_filter.mpr
  have hz : (x,y)∈pairs n (carrier (r i) (nz i)) (carrier (r j) (nz j)) d :=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨on,on'⟩,xy,h⟩
  exact ⟨Finset.mem_image_of_mem _ hz,
    Finset.disjoint_left.mpr (fun z hz mem=>(Finset.mem_insert.mp mem).elim (fun e=>f (e ▸hz)) (fun e=>g ((Finset.mem_singleton.mp e) ▸hz))),
    Finset.card_pair xy⟩

def equalAxes {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) : Family n (desired r):=
  if non : holes.Nonempty then pack _ holes.card (Finset.card_pos.mpr non)
    ((Finset.card_le_univ holes).trans (by decide : Fintype.card Corner≤4))
    ((profileChoices r i j holes fixed).image (fun x=>holes.image (fun k=>loc (x k))))
    (Finset.card_image_le.trans (profile_count r i j nz holes fixed non))
  else empty _ _

theorem equal_in {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) (x : Corner→GridPoint) (non : holes.Nonempty)
    (hit : x∈profileChoices r i j holes fixed) : holes.image (fun k=>loc (x k))∈(equalAxes r nz i j holes fixed).witnesses:=by
  unfold equalAxes;rw [dif_pos non]
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image_of_mem _ hit,(Finset.mem_filter.mp hit).2.2.2,
    Finset.card_image_of_injective _ (fun a b eq=>(Finset.mem_filter.mp hit).2.2.1 (congrArg point eq))⟩

end
end NoFourCircle.FrozenLine.Local
