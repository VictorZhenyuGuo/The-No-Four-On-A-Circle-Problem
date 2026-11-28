import NoFourOnACircleV3_3_ArithmeticScaling

/-! # Removing the angular ordering hypothesis for actual asymmetric sets -/
namespace NoFourCircle.Arithmetic
noncomputable section

structure GaussianDistinct (t : GaussianTriple) : Prop where
  p : t.1≠0
  q : t.2.1≠0
  r : t.2.2≠0
  pq : t.1≠t.2.1
  pr : t.1≠t.2.2
  qr : t.2.1≠t.2.2

structure GeometricAsymmetric (o : GaussianInt) (t : GaussianTriple) : Prop where
  cyclic : GaussianCyclic t.1 t.2.1 t.2.2
  distinct : GaussianDistinct t
  asymmetric : ¬SquareDeletion.isosceles (translatedGaussianSites o t.1 t.2.1 t.2.2)

theorem GaussianChordBounds.order (R : ℕ) (t : GaussianTriple)
    (b : GaussianChordBounds R t) (i : Fin 6) : GaussianChordBounds R (gaussianOrder i t) := by
  have rev (a b : GaussianInt) : gaussianNorm (a-b)=gaussianNorm (b-a) := by
    change (a-b).norm.natAbs=(b-a).norm.natAbs
    congr 1
    simp only [Zsqrtd.norm,Zsqrtd.re_sub,Zsqrtd.im_sub]
    ring
  have qp : gaussianNorm (t.1-t.2.1)≤R^2 := (rev _ _).trans_le b.pq
  have rp : gaussianNorm (t.1-t.2.2)≤R^2 := (rev _ _).trans_le b.pr
  have rq : gaussianNorm (t.2.1-t.2.2)≤R^2 := (rev _ _).trans_le b.qr
  fin_cases i
  · exact b
  · exact ⟨b.q,b.r,b.p,b.qr,rp,qp⟩
  · exact ⟨b.r,b.p,b.q,rp,b.pq,rq⟩
  · exact ⟨b.p,b.r,b.q,b.pr,rq,b.pq⟩
  · exact ⟨b.r,b.q,b.p,rq,qp,rp⟩
  · exact ⟨b.q,b.p,b.r,qp,b.pr,b.qr⟩

theorem exists_ordered_asymmetric (o : GaussianInt) (t : GaussianTriple)
    (g : GeometricAsymmetric o t) : ∃ i : Fin 6,OrderedAsymmetric (gaussianOrder i t) := by
  have pq:=gaussian_cyclic_area_ne _ _ _ g.cyclic g.distinct.p g.distinct.q g.distinct.pq
  have pr:=gaussian_cyclic_area_ne _ _ _ g.cyclic.swap_right g.distinct.p g.distinct.r g.distinct.pr
  have qr:=gaussian_cyclic_area_ne _ _ _ g.cyclic.rotate g.distinct.q g.distinct.r g.distinct.qr
  obtain ⟨i,hp,hq⟩ := exists_positive_gaussian_order t pq pr qr
  have cyc:=gaussianOrder_cyclic i t g.cyclic
  have pn : (gaussianOrder i t).1≠0 := by intro eq;rw [eq] at hp;simp [gaussianArea] at hp
  have rn : (gaussianOrder i t).2.2≠0 := by intro eq;rw [eq] at hq;simp [gaussianArea] at hq
  have asym : ¬SquareDeletion.isosceles (translatedGaussianSites o
      (gaussianOrder i t).1 (gaussianOrder i t).2.1 (gaussianOrder i t).2.2) := by
    rw [gaussianOrder_sites]
    exact g.asymmetric
  refine ⟨i,cyc,hp,hq,?_,?_⟩
  · intro same
    exact asym (isosceles_of_equal_area_first o _ _ _ cyc hp.ne' rn same)
  · intro same
    exact asym (isosceles_of_equal_area_second o _ _ _ cyc hq.ne' pn same)

def positiveOrder (o : GaussianInt) (t : GaussianTriple) (g : GeometricAsymmetric o t) : Fin 6 :=
  (exists_ordered_asymmetric o t g).choose

theorem positiveOrder_spec (o : GaussianInt) (t : GaussianTriple) (g : GeometricAsymmetric o t) :
    OrderedAsymmetric (gaussianOrder (positiveOrder o t g) t) :=
  (exists_ordered_asymmetric o t g).choose_spec

end
end NoFourCircle.Arithmetic
