import NoFourOnACircleV3_3_ArithmeticSmallArea

/-! # Large normalized area forces a triangle with large common factor -/
namespace NoFourCircle.Arithmetic
noncomputable section

structure GaussianChordBounds (R : ℕ) (t : GaussianTriple) : Prop where
  p : gaussianNorm t.1≤R^2
  q : gaussianNorm t.2.1≤R^2
  r : gaussianNorm t.2.2≤R^2
  pq : gaussianNorm (t.2.1-t.1)≤R^2
  qr : gaussianNorm (t.2.2-t.2.1)≤R^2
  pr : gaussianNorm (t.2.2-t.1)≤R^2

theorem normalizedTotalArea_eq (p q r : GaussianInt)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) :
    normalizedTotalArea p q r=(gaussianArea q r).natAbs/rawAreaGcd p q r+
      (gaussianArea p q).natAbs/rawAreaGcd p q r := by
  have sum : (gaussianArea q r+gaussianArea p q).natAbs=
      (gaussianArea q r).natAbs+(gaussianArea p q).natAbs := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [abs_of_pos qr,abs_of_pos pq,abs_of_pos (add_pos qr pq)]
  change (gaussianArea q r+gaussianArea p q).natAbs/rawAreaGcd p q r=_
  have dvd : rawAreaGcd p q r∣(gaussianArea p q).natAbs := Nat.gcd_dvd_left _ _
  rw [sum,Nat.add_div_of_dvd_left dvd]

theorem normalized_area_large_pair (p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r)
    (H : ℝ) (large : H≤normalizedTotalArea p q r) :
    H/2≤(gaussianTriangleCommon p q:ℝ) ∨ H/2≤(gaussianTriangleCommon q r:ℝ) := by
  have pr:=cyclic_area_transitive p q r cyclic pq qr
  obtain ⟨a,_,b⟩ := normalized_three_areas_dvd p q r cyclic pq.ne' pr.ne' qr.ne'
  have ap : 0<gaussianTriangleCommon p q := Int.gcd_pos_of_ne_zero_left _ pq.ne'
  have bp : 0<gaussianTriangleCommon q r := Int.gcd_pos_of_ne_zero_left _ qr.ne'
  have al := Nat.le_of_dvd ap a
  have bl := Nat.le_of_dvd bp b
  have ar : ((gaussianArea p q).natAbs/rawAreaGcd p q r:ℕ)≤gaussianTriangleCommon p q := al
  have br : ((gaussianArea q r).natAbs/rawAreaGcd p q r:ℕ)≤gaussianTriangleCommon q r := bl
  have bound : (normalizedTotalArea p q r:ℝ)≤
      (gaussianTriangleCommon p q:ℝ)+gaussianTriangleCommon q r := by
    rw [normalizedTotalArea_eq p q r pq qr]
    exact_mod_cast (show (gaussianArea q r).natAbs/rawAreaGcd p q r+
      (gaussianArea p q).natAbs/rawAreaGcd p q r≤gaussianTriangleCommon p q+gaussianTriangleCommon q r by omega)
  by_contra h
  push_neg at h
  linarith only [large,bound,h.1,h.2]

theorem large_normalized_area_count {ε η : ℝ} (ep : 0<ε) (e1 : ε<1) (hp : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,1≤R→∀ H : ℝ,2≤H→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (∀ t∈S,H≤normalizedTotalArea t.1 t.2.1 t.2.2)→
      (S.card:ℝ)≤C*(R:ℝ)^(4+η)*(H/2)^(-1+ε) := by
  classical
  obtain ⟨C,cp,cb⟩ := large_common_factor_cyclic_quadruples ep e1 hp
  refine ⟨2*C,mul_pos (by norm_num) cp,?_⟩
  intro R rp H hh S geometry bounds large
  let L := S.filter (fun t => H/2≤(gaussianTriangleCommon t.1 t.2.1:ℝ))
  let U := S.filter (fun t => ¬H/2≤(gaussianTriangleCommon t.1 t.2.1:ℝ))
  let V := U.image (gaussianOrder 1)
  have lh:=cb R rp (H/2) (by linarith) L
    (fun t ht => (geometry t (Finset.mem_filter.mp ht).1).cyclic)
    (fun t ht => (geometry t (Finset.mem_filter.mp ht).1).pq.ne')
    (fun t ht => ⟨(bounds t (Finset.mem_filter.mp ht).1).p,
      (bounds t (Finset.mem_filter.mp ht).1).q,(bounds t (Finset.mem_filter.mp ht).1).pq⟩)
    (fun t ht => (Finset.mem_filter.mp ht).2)
  have vh:=cb R rp (H/2) (by linarith) V
    (by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      exact (geometry w (Finset.mem_filter.mp hw).1).cyclic.rotate)
    (by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      exact (geometry w (Finset.mem_filter.mp hw).1).qr.ne')
    (by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      have b:=bounds w (Finset.mem_filter.mp hw).1
      exact ⟨b.q,b.r,b.qr⟩)
    (by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hw,hn⟩ := Finset.mem_filter.mp hw
      have g:=geometry w hw
      exact (normalized_area_large_pair w.1 w.2.1 w.2.2 g.cyclic g.pq g.qr H (large w hw)).resolve_left hn)
  have vc : V.card=U.card := Finset.card_image_of_injective _ (gaussianOrder_injective 1)
  rw [vc] at vh
  have cards : L.card+U.card=S.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have realcards : (L.card:ℝ)+(U.card:ℝ)=(S.card:ℝ) := by exact_mod_cast cards
  nlinarith only [lh,vh,realcards]

end
end NoFourCircle.Arithmetic
