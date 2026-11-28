import NoFourOnACircleV3_2_CleanPartnerTemplate

/-! # A common frozen line in the actual table of two roots -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 450000

def frozenTemplate {r n p q U V} (k : @Slots r p q U V)
    (v : Option (carrier n p q U k.val)×Option (carrier n p q U k.val)) : Table n p q U V :=
  Function.update (fun _=>(none,none)) k v

private theorem only_frozen_slot {r n p q U V} (k : @Slots r p q U V) (v) (j : Slots p q U V) (x : GridPoint)
    (hit : x∈members (r:=demands n p q U V (frozenTemplate k v) j) (frozenTemplate k v j)) : j=k := by
  by_contra ne
  simp [members,frozenTemplate,ne,points] at hit

private theorem from_same_line {r n p q U V} (k : @Slots r p q U V) (pk : key p k.val.1=k.val)
    (pq : aligned (direction r k.val.1) p q=true) (x : GridPoint) (bx : x∈carrier n p q U k.val)
    (px : p≠loc x) (qx : q≠loc x) (j : Slots p q U V) (jx : x∈carrier n p q U j.val) : j=k := by
  have kx:=key_at_point k x bx
  have jxl : aligned (direction r j.val.1) (pivot p q U j.val) (loc x)=true:=
    (List.mem_filter.mp (List.mem_toFinset.mp jx)).2
  have old : aligned (direction r k.val.1) p (loc x)=true:=
    (intercept_iff ..).mp (congrArg Prod.snd (pk.trans kx.symm))
  have heading : j.val.1=k.val.1:=by
    by_cases side:j.val∈face p U
    · rw [pivot,if_pos side] at jxl;exact along_unique px jxl old
    · rw [pivot,if_neg side] at jxl
      exact along_unique qx jxl ((intercept_iff ..).mp (((intercept_iff ..).mpr pq).symm.trans ((intercept_iff ..).mpr old)))
  apply Subtype.ext
  have jx':=key_at_point j x jx
  rw [heading] at jx'
  exact jx'.symm.trans kx

/-- Every feasible frozen record is clean once the roots are different
from its positive sites. Both opposite marks may occupy the common line. -/
theorem clean_frozen_template {r n p q U V} (k : @Slots r p q U V) (pk : key p k.val.1=k.val)
    (pq : aligned (direction r k.val.1) p q=true) (v : Option (carrier n p q U k.val)×Option (carrier n p q U k.val))
    (dis : ∀x∈points v.1,x∉points v.2)
    (free : ∀x∈points v.1++points v.2,p≠loc x ∧ q≠loc x) :
    CleanDemands (demands n p q U V (frozenTemplate k v)) := by
  let P:=frozenTemplate k v
  let D:=demands n p q U V P
  have extract (i) (x) (hx : x∈members (r:=D i) (P i)) :
      i=k ∧ x∈points v.1++points v.2:=by
    obtain rfl:=only_frozen_slot k v i x hx
    exact ⟨rfl,by simpa [P,frozenTemplate,members] using hx⟩
  apply clean_merged P
  · apply Finset.disjoint_left.mpr
    intro s hs hy
    obtain ⟨i,x,hx,rfl⟩:=(needed_iff ..).mp hs
    obtain ⟨y,hy,xy⟩:=Finset.mem_image.mp hy
    have same : y=x :=by cases y;cases x;simpa [loc] using xy
    subst y
    obtain ⟨j,l,ne,jx,lx⟩:=(shared_iff _).mp hy
    have pin:=(extract i x hx).2
    have board : x∈carrier n p q U k.val:=by
      rcases List.mem_append.mp pin with a|a <;> obtain ⟨b,_,rfl⟩:=List.mem_map.mp a <;> exact b.prop
    have e:=from_same_line k pk pq x board (free x pin).1 (free x pin).2
    exact ne ((e j jx).trans (e l lx).symm)
  · rintro (⟨i,x,hx,hy⟩|⟨i,j,ne,x,hx,y,hy,_⟩|⟨i,j,ne,x,hx,_,_,y,hy,_,_,_⟩)
    · obtain rfl:=(extract i x (List.mem_append_left _ hx)).1
      exact dis x (by simpa [P,D,demands,prescribedEntry,frozenTemplate] using hx)
        (by simpa [P,D,demands,prescribedEntry,frozenTemplate] using hy)
    · exact ne ((extract i x hx).1.trans (extract j y hy).1.symm)
    · exact ne ((extract i x (List.mem_append_right _ hx)).1.trans (extract j y (List.mem_append_right _ hy)).1.symm)

end
end NoFourCircle.ThirdLayer.MergedRootLines
