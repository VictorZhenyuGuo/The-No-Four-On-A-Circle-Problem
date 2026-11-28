import NoFourOnACircleV3_2_PopulationAlteration

/-! # Counting unordered light obstructions in the same finite set space as the three-layer law -/
namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def boardFours (n : ℕ) := (grid n).powersetCard 4

def shapeKey (v : LightTrapezoid.Site×LightTrapezoid.Shape) : Finset Site:={v.1,v.2.q,v.2.r,v.2.s}

def colKey (v : CollinearEnumeration.Quad) : Finset Site:={v.p,v.q,v.r,v.s}

def lightShapes (n R : ℕ) := (boardFours n).filter (fun z=>∃x,shapeKey x=z ∧ ∃a b : ℤ,
    Int.gcd a b=1 ∧ R<LightTrapezoid.height a b ∧ LightTrapezoid.Trapezoid n a b x.1 x.2)

def exceptionalShapes (n R : ℕ) := (boardFours n).filter (fun z=>∃x,shapeKey x=z ∧ ∃a b : ℤ,∃e : LightTrapezoid.Special,
    Int.gcd a b=1 ∧ R<LightTrapezoid.height a b ∧ LightTrapezoid.Exceptional n a b e x.1 x.2)

def lightLines (n R : ℕ) := (boardFours n).filter (fun z=>∃x,colKey x=z ∧ LightIncidence.Light n R x)

private theorem encode {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset α) (f : β→α) (good : β→Prop)
    (has : ∀z∈A,∃v,f v=z ∧ good v) : ∃B : Finset β,B.card=A.card ∧ ∀v∈B,good v:=by
  let choice (z : A):=(has z.val z.prop).choose
  have spec (z : A) : f (choice z)=z.val ∧ good (choice z):=(has z.val z.prop).choose_spec
  have inj : Function.Injective choice:=fun z t eq=>Subtype.ext ((spec z).1.symm.trans ((congrArg f eq).trans (spec t).1))
  refine ⟨Finset.univ.image choice,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  · intro v hv;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hv;exact (spec z).2

theorem light_shapes_count (n R : ℕ) (hr : 0<R) : R*(lightShapes n R).card≤480*n^5:=by
  obtain ⟨B,eq,m⟩:=encode (lightShapes n R) shapeKey _ (fun _ h=>(Finset.mem_filter.mp h).2)
  rw [←eq,←Finset.length_toList]
  exact LightTrapezoid.all_light_trapezoids hr _ B.nodup_toList (fun z hz=>m z (Finset.mem_toList.mp hz))

theorem exceptional_shapes_count (n R : ℕ) (hr : 0<R) : R*(exceptionalShapes n R).card≤768*n^4:=by
  obtain ⟨B,eq,m⟩:=encode (exceptionalShapes n R) shapeKey _ (fun _ h=>(Finset.mem_filter.mp h).2)
  rw [←eq,←Finset.length_toList]
  exact (LightTrapezoid.exceptional_trapezoid_count hr _ B.nodup_toList (fun z hz=>m z (Finset.mem_toList.mp hz))).trans_eq (by ring)

theorem light_lines_count (n R : ℕ) (hr : 0<R) : R*(lightLines n R).card≤16*n^5:=by
  obtain ⟨B,eq,m⟩:=encode (lightLines n R) colKey _ (fun _ h=>(Finset.mem_filter.mp h).2)
  let place (q : CollinearEnumeration.Quad):=q.p
  have root (q) : place q∈LightIncidence.sites q:=List.mem_cons_self
  have ins (q) (hq : q∈B) : place q∈grid n:=by
    have h:=LightIncidence.grid_site (m q hq) (root q)
    obtain ⟨h1,h2,h3,h4⟩:=h
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(place q).1.toNat,Finset.mem_range.mpr (by omega),by omega⟩,
      Finset.mem_image.mpr ⟨(place q).2.toNat,Finset.mem_range.mpr (by omega),by omega⟩⟩
  have fibers (p : Site) : R*(B.filter (fun q=>place q=p)).card≤16*n^3:=by
    let T:=B.filter (fun q=>place q=p)
    rw [←Finset.length_toList]
    apply LightIncidence.quadruples_through_point hr p _ T.nodup_toList
    intro q hq;obtain ⟨mem,e⟩:=Finset.mem_filter.mp (Finset.mem_toList.mp hq);exact ⟨m q mem,e ▸ root q⟩
  rw [←eq,Finset.card_eq_sum_card_fiberwise ins]
  simp_rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun p _=>fibers p)).trans
  simp only [Finset.sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (grid_card n)).trans_eq (by ring)

end
end NoFourCircle.SquareDeletion
