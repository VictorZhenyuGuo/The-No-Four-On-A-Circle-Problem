import NoFourOnACircleV3_2_GeometricFamilies

namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LineExceptions
open ThirdLayer SecondGeometry JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

def origin : GridPoint:=⟨0,0⟩
def profiles (T : Finset ThirdLayer.Site):=Fintype.piFinset (fun _ : Corner=>insert origin (T.image point))
def cases {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0):List (Family n (desired r)):=
  let IJ:=(Finset.univ : Finset (ι×ι));let D:=directions (R n);let T:=desired r
  (IJ.toList.map (fun ij=>crossing r ij.1 ij.2))++
  ((Finset.univ ×ˢ (T ×ˢ D)).toList.map (fun g=>pinned r nz g.1 g.2.1 (loc g.2.2)))++
  ((IJ ×ˢ D).toList.map (fun h=>joined r nz h.1.1 h.1.2 (loc h.2)))++
  ((IJ ×ˢ ((Finset.univ : Finset (Finset Corner)) ×ˢ profiles T)).toList.map (fun g=>equalAxes r nz g.1.1 g.1.2 g.2.1 g.2.2))

theorem cases_count {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) :
    let m:=Fintype.card ι;let t:=(desired r).card;let d:=(directions (R n)).card
    (cases r nz).length≤m^2+m*(t*d)+m^2*d+m^2*(16*(1+t)^4):=by
  intro m t d
  have prof : (profiles (desired r)).card≤(1+t)^4:=by
    rw [profiles,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,show Fintype.card Corner=4 by decide]
    apply Nat.pow_le_pow_left
    exact (Finset.card_insert_le ..).trans (by simpa [Nat.add_comm] using Nat.add_le_add_right (Finset.card_image_le (f:=point) (s:=desired r)) 1)
  simp only [cases,List.length_append,List.length_map,Finset.length_toList,Finset.card_product,Finset.card_univ,Fintype.card_prod,
    show Fintype.card (Finset Corner)=16 by decide,pow_two]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ prof)) _

theorem cross_case {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (i j : ι) : crossing r i j∈cases r nz:=by
  apply List.mem_append_left;apply List.mem_append_left;apply List.mem_append_left
  exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩

theorem pin_case {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (i : ι) {t d} (ht : t∈desired r) (hd : d∈directions (R n)) :
    pinned r nz i t (loc d)∈cases r nz:=by
  apply List.mem_append_left;apply List.mem_append_left;apply List.mem_append_right
  exact List.mem_map.mpr ⟨(i,t,d),Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨ht,hd⟩⟩),rfl⟩

theorem join_case {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (i j : ι) {d} (hd : d∈directions (R n)) :
    joined r nz i j (loc d)∈cases r nz:=by
  apply List.mem_append_left;apply List.mem_append_right
  exact List.mem_map.mpr ⟨((i,j),d),Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,hd⟩),rfl⟩

theorem axes_case {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (i j : ι) (holes : Finset Corner) {f}
    (hf : f∈profiles (desired r)) : equalAxes r nz i j holes f∈cases r nz:=by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨((i,j),holes,f),Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨Finset.mem_univ _,hf⟩⟩),rfl⟩

/-- Deterministic nonidentity conditions on the positive marks and on the
supporting lines. They are independent of the subsequent line-label choices. -/
structure Clean {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) : Prop where
  different : ∀i j,i≠j→transverse r i j ∨ Disjoint (supp r i) (supp r j)
  freeCross : ∀i j,i≠j→∀x∈supp r i,x∈supp r j → loc x∉desired r
  freeHeavy : ∀i j,i≠j→∀d∈directions (R n),proper (carrier (r i) (nz i)) (carrier (r j) (nz j)) (loc d)
  oneHeavy : ∀i j,i≠j→∀y∈supp r j,loc y∈desired r→∀d∈directions (R n),properPin (carrier (r i) (nz i)) (loc y) (loc d)
  fixedHeavy : ∀i j,i≠j→∀x∈supp r i,∀y∈supp r j,loc x∈desired r→ loc y∈desired r→¬heavy n (directions (R n)) x y
  fixedAxes : ∀i j,i≠j→∀x : Corner→GridPoint,(∀k,x k∈cornerLine r i j k) → (∀k,loc (x k)∈desired r) →
    Function.Injective x → ¬axisRelation x

end
end NoFourCircle.FrozenLine.Local
