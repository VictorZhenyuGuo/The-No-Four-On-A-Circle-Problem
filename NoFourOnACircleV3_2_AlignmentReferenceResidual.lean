import NoFourOnACircleV3_2_AlignmentResidual
import NoFourOnACircleV3_2_CrossingAll

namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LineExceptions
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem two_fresh {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (ij : i≠j) (a b : Bool)
    (x y : GridPoint) (free : loc x∉desired r ∧ loc y∉desired r) (U : Finset (∀k,Entry (r k)))
    (using' : ∀u∈U,x∈markedSites a (u i) ∧ y∈markedSites b (u j)) :
    ∑u∈U,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+2) := by
  classical
  by_cases non : U.Nonempty
  · obtain ⟨u0,hu⟩:=non
    have on {n} {s : Demand n} {u : Entry s} {t z} (h : z∈markedSites t u) : z∈line n s.d s.p:=by
      have lies (v : Option (line n s.d s.p)) (g : z∈points v) : z∈line n s.d s.p:=by obtain ⟨p,_,rfl⟩:=List.mem_map.mp g;exact p.property
      cases t with
      | false=>exact lies _ h
      | true=>exact lies _ h
    have ix:=on (using' u0 hu).1;have jy:=on (using' u0 hu).2
    let e (k : ι) : Entry (r k):=if k=i then tagged a (pinAt (line n (r k).d (r k).p) x)
      else if k=j then tagged b (pinAt (line n (r k).d (r k).p) y) else (none,none)
    have dim : arity r e=2:=by
      rw [dimension]
      have cost (k : ι) : size (e k).1 (e k).2=(if k=i then 1 else 0)+(if k=j then 1 else 0) :=by
        by_cases l : k=i
        · subst k;cases a <;> simp [e,tagged,ij,pinAt,ix,size]
        by_cases l' : k=j
        · subst k;cases b <;> simp [e,tagged,ij.symm,pinAt,jy,size]
        · simp [e,l,l',size]
      simp [cost,Finset.sum_add_distrib]
    have points' k (v : line n (r k).d (r k).p) (h : (e k).1=some v ∨ (e k).2=some v) : v.val=x ∨ v.val=y:=by
      by_cases l : k=i
      · subst k;left;cases a <;> simp [e,tagged,pinAt,ix] at h <;> exact (congrArg Subtype.val h).symm
      by_cases l' : k=j
      · subst k;right;cases b <;> simp [e,tagged,pinAt,jy,ij.symm] at h <;> exact (congrArg Subtype.val h).symm
      · simp [e,l,l'] at h
    have dis k (v : line n (r k).d (r k).p) (old : (r k).first=some v ∨ (r k).second=some v)
        (add : (e k).1=some v ∨ (e k).2=some v) : False:=by
      have pin : loc v.val∈desired r := by
        apply (needed_iff r _ _).mpr
        refine ⟨k,v.val,?_,rfl⟩
        rcases old with h|h
        · exact List.mem_append_left _ (by simp [points,h])
        · exact List.mem_append_right _ (by simp [points,h])
      exact (points' k v add).elim (fun h=>free.1 (h ▸pin)) (fun h=>free.2 (h ▸pin))
    apply (formal_fixed r α β H ap a1 bp b1 hp np nz e
      (fun k=>⟨fun v h add=>dis k v (Or.inl h) (Or.inl add),fun v h add=>dis k v (Or.inr h) (Or.inr add)⟩) U ?_).trans_eq (by rw [dim])
    intro u hu k
    by_cases z : k=i
    · subst k;simpa only [e,if_pos rfl] using pin_works (using' u hu).1
    by_cases z' : k=j
    · subst k;simpa only [e,if_neg ij.symm,if_pos rfl] using pin_works (using' u hu).2
    · simp [e,z,z',pinsOption]
  · rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.sum_empty];have hh:=hp.le;positivity

/-- Independent reference-side estimate for the same extra heavy incidence
in two distinct record coordinates, with arbitrary old/new labels. -/
theorem formal_alignment_residual {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (hp : 2<H) (np : 0<n)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (i j : ι) (ij : i≠j) (a b : Bool) (d : ThirdLayer.Direction)
    (ok : proper (carrier (r i) (nz i)) (carrier (r j) (nz j)) d) :
    ∑u∈alignedTerms r nz i j a b d,|coefficient r u*formalEntry α β H r u| ≤ (4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+1) := by
  let U:=alignedTerms r nz i j a b d
  let Z:=freeAlignments r nz i j d
  let P (z : ThirdLayer.Site×ThirdLayer.Site) (u : ∀k,Entry (r k)):=point z.1∈markedSites a (u i) ∧ point z.2∈markedSites b (u j)
  let w u:=|coefficient r u*formalEntry α β H r u|
  let rate:=(4*H)^Fintype.card ι/(n:ℚ)^(prescribed r+2)
  let f z u:=if P z u then w u else 0
  have per z (hz : z∈Z) : (∑u∈U,f z u)≤rate:=by
    have safe:=Finset.disjoint_left.mp (Finset.mem_filter.mp hz).2
    have dis : loc (point z.1)∉desired r ∧ loc (point z.2)∉desired r:=⟨fun e=>safe e (Finset.mem_insert_self ..),fun e=>safe e (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have bound:=two_fresh r α β H ap a1 bp b1 hp np nz i j ij a b (point z.1) (point z.2) dis (U.filter (P z))
      (fun u hu=>(Finset.mem_filter.mp hu).2)
    simpa only [f,P,w,Finset.sum_filter,rate] using bound
  have one u (hu : u∈U) : w u≤∑z∈Z,f z u:=by
    obtain ⟨z,hz,h⟩:=(Finset.mem_filter.mp hu).2.2.2
    apply (show w u=f z u by simp [f,P,h]).le.trans
    exact Finset.single_le_sum (s:=Z) (f:=fun z=>f z u) (fun z _=>by dsimp only [f];split;exact abs_nonneg _;rfl) hz
  have num : Z.card≤n:=(Finset.card_filter_le ..).trans (alignment_count _ _ _ _ ok)
  have hH:=hp.le
  have r0 : 0≤rate:=by unfold rate;positivity
  have hn : (n:ℚ)≠0:=by exact_mod_cast np.ne'
  change (∑u∈U,w u)≤_
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum per).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast num : (Z.card:ℚ)≤n) r0).trans_eq
  dsimp only [rate];simp only [pow_add];field_simp

end
end NoFourCircle.FrozenLine
