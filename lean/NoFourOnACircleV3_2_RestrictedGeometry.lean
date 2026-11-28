import NoFourOnACircleV3_2_RestrictedBound

namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots

/-- On the grid the direction-based encoding agrees with the intrinsic
parallel-chord and perpendicular-bisector description of an isosceles trapezoid. -/
theorem hasBases_iff_isosceles {n Z} (sub : Z⊆grid n) : hasBases n Z ↔ isosceles Z := by
  refine ⟨?_,hasBases_of_isosceles sub⟩
  rintro ⟨⟨x,f⟩,eq,a,b,prim,_,_,_,_,⟨u,v,nu,xa,xb,ya,yb⟩,perp,sep⟩
  have ab : a≠0 ∨ b≠0:=by
    by_contra! zero
    rw [zero.1,zero.2] at prim
    simp at prim
  refine ⟨x,f,eq,?_,?_,?_,sep⟩
  · rcases ab with la|lb
    · exact Or.inl (fun z=>mul_ne_zero nu la (xa.symm.trans (sub_eq_zero.mpr z)))
    · exact Or.inr (fun z=>mul_ne_zero nu lb (xb.symm.trans (sub_eq_zero.mpr z)))
  · rw [xa,xb,ya,yb];ring
  · rw [xa,xb,mul_assoc,mul_assoc,←mul_add,perp,mul_zero]

theorem restricted_intrinsic_iff {n S} : admissibleRestricted n S ↔
    S⊆grid n ∧ ∀Z⊆S,Z.card=4 → ¬(straight Z ∨ isosceles Z) := by
  constructor <;> rintro ⟨board,ok⟩ <;> refine ⟨board,?_⟩ <;> intro Z sub four
  · simpa only [←hasBases_iff_isosceles (sub.trans board)] using ok Z sub four
  · simpa only [hasBases_iff_isosceles (sub.trans board)] using ok Z sub four

end NoFourCircle.SquareDeletion
