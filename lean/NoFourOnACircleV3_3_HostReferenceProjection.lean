import NoFourOnACircleV3_3_HostWitnessSums
import NoFourOnACircleV3_3_HostFixedReference

/-! # Independent label costs for a prescribed set of distinct fresh sites -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def slice {n host d p} (w : Finset ThirdLayer.Site) (v : Option (line n host d p)) :=
  match v with
  | none => none
  | some q => if loc q.val∈w then some q else none

def reduced {ι : Type*} {n host} (r : ι→Demand n host) (w : Finset ThirdLayer.Site) (u : ∀i,Entry (r i)) (k : ι) : Entry (r k):=
  (slice w (u k).1,slice w (u k).2)

private def smallOptions {n host d p} (w : Finset ThirdLayer.Site) : Finset (Option (line n host d p)) :=
  {none} ∪ (((Finset.univ : Finset (line n host d p)).filter (fun q=>loc q.val∈w)).image some)

private theorem optionCount {n host d p} (w : Finset ThirdLayer.Site) : (smallOptions (n:=n) (host:=host) (d:=d) (p:=p) w).card≤w.card+1:=by
  let L:=line n host d p
  let S:=(Finset.univ : Finset L).filter (fun q=>loc q.val∈w)
  have card : S.card≤w.card:=by
    apply Finset.card_le_card_of_injOn (fun v : L=>loc v.val) (fun x hx=>(Finset.mem_filter.mp hx).2)
    intro x _ y _ eq;exact Subtype.ext (congrArg point eq)
  exact (Finset.card_union_le ..).trans (by simpa [Nat.add_comm] using Nat.add_le_add_left ((Finset.card_image_le (f:=some) (s:=S)).trans card) 1)

private theorem reduced_mem {n host d p} (w : Finset ThirdLayer.Site) (v : Option (line n host d p)) : slice w v∈smallOptions w:=by
  cases v with
  | none=>simp [slice,smallOptions]
  | some x=>
    by_cases h : loc x.val∈w <;> simp [slice,smallOptions,h]

private theorem slice_mem {n host d p} (w : Finset ThirdLayer.Site) (v : Option (line n host d p)) (x : line n host d p) : slice w v=some x ↔ v=some x ∧ loc x.val∈w:=by
  cases v with
  | none=>simp [slice]
  | some y=>by_cases eq : loc y.val∈w <;> simp [slice,eq] <;> aesop

private theorem slice_points {n host d p} (w : Finset ThirdLayer.Site) (v : Option (line n host d p)) (x : GridPoint) :
    x∈points (slice w v) ↔ x∈points v ∧ loc x∈w :=by
  cases v with
  | none=>simp [slice,points]
  | some y=>by_cases h : loc y.val∈w <;> simp [slice,points,h] <;> aesop

theorem needed_card {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) : (needed r u).card≤arity r u:=
  Finset.card_image_le.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

private theorem reduced_covers {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (w : Finset ThirdLayer.Site)
    (u : ∀i,Entry (r i)) (hit : w⊆needed r u) : w⊆needed r (reduced r w u):=by
  intro x hx
  obtain ⟨k,y,hy,e⟩:=(needed_iff r u x).mp (hit hx)
  apply (needed_iff r _ x).mpr
  refine ⟨k,y,?_,e⟩
  rcases List.mem_append.mp hy with f|g
  · exact List.mem_append_left _ ((slice_points w _ y).mpr ⟨f,e ▸hx⟩)
  · exact List.mem_append_right _ ((slice_points w _ y).mpr ⟨g,e ▸hx⟩)

/-- Every fresh distinct point costs a separate power of n in the independent
calculation, even if it was seen in several records or has different labels.
The multiplicity factor is independent of n. -/
theorem projected_reference {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (w : Finset ThirdLayer.Site) (fresh : Disjoint (desired r) w)
    (U : Finset (∀k,Entry (r k))) (hit : ∀u∈U,w⊆needed r u) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ ((w.card+1:ℕ):ℚ)^(2*Fintype.card ι)*
      ((4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+w.card)) := by
  let S:=U.image (reduced r w)
  let R : Finset (∀k,Entry (r k)):=Fintype.piFinset (fun k=>(smallOptions (n:=n) (host:=host) (d:=(r k).d) (p:=(r k).p) w) ×ˢ (smallOptions w))
  have count : S.card≤(w.card+1)^(2*Fintype.card ι):=by
    have sub : S⊆R:=by
      intro e he;obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp he
      exact Fintype.mem_piFinset.mpr (fun k=>Finset.mem_product.mpr ⟨reduced_mem w (u k).1,reduced_mem w (u k).2⟩)
    apply (Finset.card_le_card sub).trans
    rw [Fintype.card_piFinset]
    calc _ ≤ ∏_k : ι,(w.card+1)*(w.card+1) := Finset.prod_le_prod' (fun k _=>by rw [Finset.card_product];exact Nat.mul_le_mul (optionCount w) (optionCount w))
         _ = _ := by simp [pow_mul,pow_two]
  let cost u:=|coefficient r u*formalEntry α β H r u|
  let rate:=(4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+w.card)
  have hh : 0≤H:=by linarith
  have positive : 0≤rate:=by dsimp only [rate];positivity
  have fiber e (he : e∈S) : (∑u∈U.filter (fun u=>reduced r w u=e),cost u)≤rate:=by
    obtain ⟨u0,hu,eq⟩:=Finset.mem_image.mp he
    subst e
    let e:=reduced r w u0
    have no k (p : line n host (r k).d (r k).p) (dem : (r k).first=some p ∨ (r k).second=some p) (extra : (e k).1=some p ∨ (e k).2=some p) : False:=by
      have new : loc p.val∈w:=extra.elim (fun h=>((slice_mem w _ p).mp h).2) (fun h=>((slice_mem w _ p).mp h).2)
      apply Finset.disjoint_left.mp fresh _ new;apply (needed_iff r _ _).mpr
      refine ⟨k,p.val,?_,rfl⟩;rcases dem with h|h
      · exact List.mem_append_left _ (by simp [points,h])
      · exact List.mem_append_right _ (by simp [points,h])
    have m:=formal_fixed r α β H ap a1 bp b1 hp np nz e
      (fun k=>⟨fun v h add=>no k v (Or.inl h) (Or.inl add),fun v h add=>no k v (Or.inr h) (Or.inr add)⟩)
      (U.filter (fun u=>reduced r w u=e)) (fun u h k=>by
        have h':=congrFun (Finset.mem_filter.mp h).2 k
        rw [←h'];exact ⟨fun v g=>((slice_mem w _ v).mp g).1,fun v g=>((slice_mem w _ v).mp g).1⟩)
    apply m.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have sz : w.card≤arity r e:=(Finset.card_le_card (reduced_covers r w u0 (hit u0 hu))).trans (needed_card r e)
    exact pow_le_pow_right₀ (by exact_mod_cast np : (1:ℚ)≤n) (Nat.add_le_add_left sz _)
  have eq:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=S) (g:=reduced r w) (fun u hu=>Finset.mem_image_of_mem _ hu) cost
  rw [←eq]
  apply (Finset.sum_le_sum fiber).trans
  rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) positive

end
end NoFourCircle.HostFrozenLine
