import NoFourOnACircleV3_3_ArithmeticSymmetry

/-! # Choosing a positive angular order without an orientation assumption -/
namespace NoFourCircle.Arithmetic
noncomputable section

def gaussianOrder (i : Fin 6) (t : GaussianTriple) : GaussianTriple :=
  ![t,(t.2.1,t.2.2,t.1),(t.2.2,t.1,t.2.1),
    (t.1,t.2.2,t.2.1),(t.2.2,t.2.1,t.1),(t.2.1,t.1,t.2.2)] i

theorem gaussianOrder_cyclic (i : Fin 6) (t : GaussianTriple)
    (cyclic : GaussianCyclic t.1 t.2.1 t.2.2) :
    GaussianCyclic (gaussianOrder i t).1 (gaussianOrder i t).2.1 (gaussianOrder i t).2.2 := by
  fin_cases i
  · exact cyclic
  · exact cyclic.rotate
  · exact cyclic.rotate.rotate
  · exact cyclic.swap_right
  · exact cyclic.swap_right.rotate
  · exact cyclic.swap_right.rotate.rotate

theorem gaussianOrder_sites (i : Fin 6) (o : GaussianInt) (t : GaussianTriple) :
    translatedGaussianSites o (gaussianOrder i t).1 (gaussianOrder i t).2.1 (gaussianOrder i t).2.2=
      translatedGaussianSites o t.1 t.2.1 t.2.2 := by
  fin_cases i
  all_goals ext z;simp only [gaussianOrder,
    translatedGaussianSites,Finset.mem_insert,Finset.mem_singleton];tauto

theorem gaussianOrder_injective (i : Fin 6) : Function.Injective (gaussianOrder i) := by
  intro x y eq
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨p,q,r⟩
  fin_cases i
  all_goals
    dsimp [gaussianOrder] at eq
    simp only [Prod.mk.injEq] at eq ⊢
    tauto

theorem exists_positive_gaussian_order (t : GaussianTriple)
    (pq : gaussianArea t.1 t.2.1≠0)
    (pr : gaussianArea t.1 t.2.2≠0)
    (qr : gaussianArea t.2.1 t.2.2≠0) :
    ∃ i : Fin 6,0<gaussianArea (gaussianOrder i t).1 (gaussianOrder i t).2.1 ∧
      0<gaussianArea (gaussianOrder i t).2.1 (gaussianOrder i t).2.2 := by
  have anti (a b : GaussianInt) : gaussianArea a b= -gaussianArea b a := by
    dsimp [gaussianArea];ring
  by_cases h1 : 0<gaussianArea t.1 t.2.1
  · by_cases h2 : 0<gaussianArea t.2.1 t.2.2
    · exact ⟨0,h1,h2⟩
    · have rq : 0<gaussianArea t.2.2 t.2.1 := by rw [anti];omega
      by_cases h3 : 0<gaussianArea t.1 t.2.2
      · exact ⟨3,h3,rq⟩
      · have rp : 0<gaussianArea t.2.2 t.1 := by rw [anti];omega
        exact ⟨2,rp,h1⟩
  · have qp : 0<gaussianArea t.2.1 t.1 := by rw [anti];omega
    by_cases h2 : 0<gaussianArea t.2.1 t.2.2
    · by_cases h3 : 0<gaussianArea t.1 t.2.2
      · exact ⟨5,qp,h3⟩
      · have rp : 0<gaussianArea t.2.2 t.1 := by rw [anti];omega
        exact ⟨1,h2,rp⟩
    · have rq : 0<gaussianArea t.2.2 t.2.1 := by rw [anti];omega
      exact ⟨4,rq,qp⟩

theorem gaussian_cyclic_area_ne (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pn : p≠0) (qn : q≠0) (different : p≠q) : gaussianArea p q≠0 := by
  have injective : Function.Injective gaussianPoint := by
    intro a b eq
    exact Zsqrtd.ext (congrArg GridPoint.x eq) (congrArg GridPoint.y eq)
  apply triangleQ_ne_of_realConcyclic (gaussianPoint p) (gaussianPoint q) (gaussianPoint r) cyclic
  · intro eq;apply pn;apply injective;exact eq
  · intro eq;apply qn;apply injective;exact eq
  · exact fun eq => different (injective eq)

end
end NoFourCircle.Arithmetic
