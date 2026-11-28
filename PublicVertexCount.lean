import NoFourOnACircleV3_2_ThirdPublicResources
import NoFourOnACircleV3_2_ThinningTail
import NoFourOnACircleV3_3_DirectionsSharp

namespace NoFourCircle.PublicVertexCount
open FirstDirections FirstLineGraph SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite resource inventory bounds the number of encoded vertices as soon as
each physical address determines its code on the incidence witnesses. -/
private theorem image_bound {I A V : Type*} [DecidableEq A] [DecidableEq V]
    (S : Finset I) (T : Finset A) (address : I → A) (code : I → V)
    (valid : ∀ x ∈ S, address x ∈ T)
    (identifies : ∀ x ∈ S, ∀ y ∈ S, address x = address y → code x = code y) :
    (S.image code).card ≤ T.card := by
  classical
  by_cases h : S.Nonempty
  · let decode (a : A) : V := if hx : ∃x ∈ S, address x = a then code hx.choose else code h.choose
    apply Finset.card_le_card_of_surjOn decode
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    have chosen : ∃y ∈ S, address y = address x := ⟨x,hx,rfl⟩
    refine ⟨address x,valid x hx,?_⟩
    simp only [decode,dif_pos chosen]
    exact identifies _ chosen.choose_spec.1 _ hx chosen.choose_spec.2
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private def labels (n r : ℕ) := (Finset.univ : Finset (Dir r)) ×ˢ ThirdGraph.offsets n r

private theorem label_count (n r : ℕ) :
    (labels n r).card = (inventory r).length * (8*r*n+1) := by
  have h : (ThirdGraph.offsets n r).card = 8*r*n+1 := by
    unfold ThirdGraph.offsets
    rw [Int.card_Icc,show 4*(r:ℤ)*n+1- -(4*(r:ℤ)*n)=((8*r*n+1:ℕ):ℤ) by push_cast;ring]
    exact Int.toNat_natCast _
  simp [labels,h]

def firstPublic (n r : ℕ) : Finset (firstGraph n r).Vertex :=
  Finset.univ.filter (fun v => ∃p, v ∈ (firstGraph n r).verticesOf p)

theorem first_public_count (n r : ℕ) :
    (firstPublic n r).card ≤ (inventory r).length * (8*r*n+1) := by
  let code (x : Dir r × Site n) := vertex x.1 (lineLabel (direction r x.1) x.2)
  let address (x : Dir r × Site n) := (x.1,intercept (direction r x.1) x.2)
  have b := image_bound (Finset.univ : Finset (Dir r × Site n)) (labels n r) address code
    (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,ThirdGraph.intercept_in_range x.1 x.2⟩)
    (by
      rintro ⟨i,p⟩ _ ⟨j,q⟩ _ eq
      obtain rfl : i=j := congrArg Prod.fst eq
      exact congrArg (vertex i) ((label_eq _ _ _).2 (congrArg Prod.snd eq)))
  rw [←label_count]
  apply (Finset.card_le_card ?_).trans b
  intro v hv
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hv).2
  change v ∈ (List.finRange (inventory r).length).map _ at hp
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hp
  exact Finset.mem_image.mpr ⟨(i,p),Finset.mem_univ _,eq⟩

private def secondLineCode {n r} (old : Finset (Site n)) (x : Dir r × Site n) :
    (secondGraph r old).Vertex := vertex (slot 0 x.1) (key r old (slot 0 x.1) x.2)

private def secondAxisCode {n r} (old : Finset (Site n)) (x : Dir r × Site n × Site n) :
    (secondGraph r old).Vertex := vertex (slot 1 x.1) (key r old (slot 1 x.1) x.2.1)

private def axisWitness {n} (r : ℕ) (old : Finset (Site n)) : Finset (Dir r × Site n × Site n) :=
  Finset.univ.filter (fun (i,p,u) => partner old (direction r i) p = some u)

/-- Only lines used by an edge and bisectors with an actual old partner are public.
The alternative axis code is private to its site. -/
def secondPublic {n} (r : ℕ) (old : Finset (Site n)) : Finset (secondGraph r old).Vertex :=
  Finset.univ.image (secondLineCode old) ∪ (axisWitness r old).image (secondAxisCode old)

theorem second_public_iff {n r} (old : Finset (Site n)) (v : (secondGraph r old).Vertex) :
    v ∈ secondPublic r old ↔
    (∃(i : Dir r) (p : Site n), v = vertex (slot 0 i) (key r old (slot 0 i) p)) ∨
    (∃(i : Dir r) (p u : Site n), partner old (direction r i) p=some u ∧
      v=vertex (slot 1 i) (key r old (slot 1 i) p)) := by
  classical
  simp [secondPublic,secondLineCode,secondAxisCode,axisWitness,eq_comm]

theorem second_public_count {n} (r : ℕ) (old : Finset (Site n)) :
    (secondPublic r old).card ≤ 2 * (inventory r).length * (8*r*n+1) := by
  let lineAddress (x : Dir r × Site n) := (x.1,intercept (direction r x.1) x.2)
  have lines := image_bound (Finset.univ : Finset (Dir r × Site n)) (labels n r)
    lineAddress (secondLineCode old)
    (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,ThirdGraph.intercept_in_range x.1 x.2⟩)
    (by
      rintro ⟨i,p⟩ _ ⟨j,q⟩ _ eq
      obtain rfl : i=j := congrArg Prod.fst eq
      exact congrArg (vertex (slot 0 i)) ((line_key old i p q).2 (congrArg Prod.snd eq)))
  let axisAddress (x : Dir r × Site n × Site n) := (x.1,polar (direction r x.1) x.2.1 x.2.2)
  have axes := image_bound (axisWitness r old) (labels n r) axisAddress (secondAxisCode old)
    (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,ThirdGraph.polar_in_range x.1 x.2.1 x.2.2⟩)
    (by
      rintro ⟨i,p,u⟩ hp ⟨j,q,v⟩ hq eq
      obtain rfl : i=j := congrArg Prod.fst eq
      have pu : partner old (direction r i) p = some u := (Finset.mem_filter.mp hp).2
      have qv : partner old (direction r i) q = some v := (Finset.mem_filter.mp hq).2
      apply congrArg (vertex (slot 1 i))
      apply (axis_key old i p q).2
      simp [keyValue,pu,qv,show polar (direction r i) p u=polar (direction r i) q v from congrArg Prod.snd eq])
  unfold secondPublic
  apply (Finset.card_union_le ..).trans
  rw [label_count] at lines axes
  linarith only [lines,axes]

/-- A single physical public-inventory bound for all three ambient graphs. -/
theorem all_public_counts {n r : ℕ} (hn : 1≤n) (hr : 1≤r)
    (M : Finset (Site n)) (old : Bool → Finset (Site n)) :
    (firstPublic n r).card ≤ 72*r^3*n ∧
    (secondPublic r M).card ≤ 72*r^3*n ∧
    ((ThirdGraph.pool (r:=r) old).filter (fun z=>ThirdGraph.isPublic z=true)).card ≤ 72*r^3*n := by
  have inv : (inventory r).length ≤ 2*r*(r+1) := by
    simpa only [inventory,Finset.length_toList] using heavy_card_sharp r
  have a : (inventory r).length ≤ 4*r*r := by
    apply inv.trans
    nlinarith only [Nat.mul_le_mul_left r hr]
  have rn : 1≤r*n := by simpa using Nat.mul_le_mul hr hn
  have b : 8*r*n+1 ≤ 9*r*n := by nlinarith only [rn]
  have c : 2*(inventory r).length*(8*r*n+1) ≤ 72*r^3*n := by
    calc
      _ ≤ (2*(4*r*r))*(9*r*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
      _ = _ := by ring
  refine ⟨(first_public_count n r).trans ?_,(second_public_count r M).trans c,?_⟩
  · apply le_trans _ c
    exact Nat.mul_le_mul_right _ (by omega)
  · exact (Finset.card_le_card (ThirdGraph.public_contained old)).trans ((ThirdGraph.public_count n r).trans c)

/-- Whole numerical carriers, including isolated codes, obey the separate total
bound. The ambient graph always has exactly one potential edge per grid site. -/
theorem all_carriers {n r : ℕ} (hr : 1≤r) (M : Finset (Site n)) (old : Bool → Finset (Site n)) :
    (firstGraph n r).vertexCount ≤ 12*r^2*n^2 ∧
    (secondGraph r M).vertexCount ≤ 12*r^2*n^2 ∧
    (ThirdGraph.graph r old).vertexCount ≤ 12*r^2*n^2 ∧
    (firstGraph n r).edgeCount = n*n ∧ (secondGraph r M).edgeCount = n*n ∧
    (ThirdGraph.graph r old).edgeCount = n*n := by
  have a : (inventory r).length ≤ 4*r^2 := by
    change (heavy r).toList.length ≤ _
    rw [Finset.length_toList]
    apply (heavy_card_sharp r).trans
    nlinarith only [Nat.mul_le_mul_left r hr]
  have c : 3*(inventory r).length*(n*n) ≤ 12*r^2*n^2 := by
    calc
      _ ≤ (3*(4*r^2))*(n*n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
      _ = _ := by ring
  refine ⟨?_,?_,(ThirdGraph.vertex_bound old).trans c,rfl,rfl,rfl⟩
  · change (inventory r).length*(n*n) ≤ _
    apply le_trans _ c
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [(SecondGraph.counts M).2.1]
    apply le_trans _ c
    exact Nat.mul_le_mul_right _ (by omega)

/-- The retained degree on every list of edges is zero at an isolated vertex,
including carriers padded with unused numeric codes. -/
theorem isolated_retained_test (G : FiniteTypedHypergraph) (v : G.Vertex)
    (isolated : ∀ e, v ∉ G.verticesOf e) (ys : List G.Edge) (threshold : ℚ) (h : 0≤threshold) :
    (ys.countP (fun e => decide (v ∈ G.verticesOf e)) : ℚ) = 0 ∧
    ¬threshold < (ys.countP (fun e => decide (v ∈ G.verticesOf e)) : ℚ) := by
  have z : ys.countP (fun e => decide (v ∈ G.verticesOf e))=0 := by
    apply List.countP_eq_zero.mpr
    intro e _
    simp [isolated e]
  simp [z,h]

end
end NoFourCircle.PublicVertexCount
