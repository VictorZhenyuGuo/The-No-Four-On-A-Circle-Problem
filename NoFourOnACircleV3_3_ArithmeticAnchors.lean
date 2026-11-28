import NoFourOnACircleV3_3_ArithmeticAsymmetricCount

/-! # Encoding actual four-element lattice sets by one anchor and three vectors -/
namespace NoFourCircle.Arithmetic
noncomputable section
open ThirdLayer SquareDeletion EuclideanSemantics

def siteGaussian (p : Site) : GaussianInt := ⟨p.1,p.2⟩

theorem siteGaussian_injective : Function.Injective siteGaussian := by
  intro p q h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

theorem gaussianSite_siteGaussian (p : Site) : gaussianSite (siteGaussian p)=p := rfl

theorem gaussianCyclic_of_translated_sites (o p q r : GaussianInt)
    (cyclic : euclideanCyclic (translatedGaussianSites o p q r)) : GaussianCyclic p q r := by
  obtain ⟨a,b,rad,points⟩ := cyclic
  refine ⟨a-o.re,b-o.im,rad,?_⟩
  intro z hz
  have step (w : GaussianInt) (hw : gaussianSite (o+w)∈translatedGaussianSites o p q r) :
      OnRealCircle (a-o.re) (b-o.im) rad (gaussianPoint w) := by
    have eq:=points _ hw
    dsimp [gaussianSite,OnRealCircle,gaussianPoint] at eq ⊢
    push_cast at eq
    linear_combination eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · have h:=step 0 (by simp [translatedGaussianSites])
    exact h
  · exact step p (by simp [translatedGaussianSites])
  · exact step q (by simp [translatedGaussianSites])
  · exact step r (by simp [translatedGaussianSites])

theorem gaussian_chords_of_diameter (o : GaussianInt) (t : GaussianTriple) (R : ℕ)
    (diameter : diameterAtMost (translatedGaussianSites o t.1 t.2.1 t.2.2) R) :
    GaussianChordBounds R t := by
  have bound (a b : GaussianInt)
      (ha : gaussianSite (o+a)∈translatedGaussianSites o t.1 t.2.1 t.2.2)
      (hb : gaussianSite (o+b)∈translatedGaussianSites o t.1 t.2.1 t.2.2) :
      gaussianNorm (b-a)≤R^2 := by
    have h:=diameter _ hb _ ha
    have eq : (gaussianNorm (b-a):ℝ)≤(R:ℝ)^2 := by
      rw [←gaussianNorm_real]
      dsimp [gaussianSite] at h ⊢
      push_cast at h ⊢
      nlinarith only [h]
    exact_mod_cast eq
  have z : gaussianSite (o+0)∈translatedGaussianSites o t.1 t.2.1 t.2.2 := by simp [translatedGaussianSites]
  have p : gaussianSite (o+t.1)∈translatedGaussianSites o t.1 t.2.1 t.2.2 := by simp [translatedGaussianSites]
  have q : gaussianSite (o+t.2.1)∈translatedGaussianSites o t.1 t.2.1 t.2.2 := by simp [translatedGaussianSites]
  have r : gaussianSite (o+t.2.2)∈translatedGaussianSites o t.1 t.2.1 t.2.2 := by simp [translatedGaussianSites]
  exact ⟨by simpa using bound 0 t.1 z p,by simpa using bound 0 t.2.1 z q,
    by simpa using bound 0 t.2.2 z r,bound _ _ p q,bound _ _ q r,bound _ _ p r⟩

structure FourSetData (Z : Finset Site) where
  anchor : Site
  triple : GaussianTriple
  reconstruct : translatedGaussianSites (siteGaussian anchor) triple.1 triple.2.1 triple.2.2=Z
  distinct : GaussianDistinct triple
  anchor_mem : anchor∈Z

theorem nonempty_fourSetData (Z : Finset Site) (card : Z.card=4) : Nonempty (FourSetData Z) := by
  classical
  obtain ⟨o,p,q,r,op,oq,orr,pq,pr,qr,eq⟩ := Finset.card_eq_four.mp card
  let a:=siteGaussian o
  let x:=siteGaussian p-a
  let y:=siteGaussian q-a
  let z:=siteGaussian r-a
  have inject:=siteGaussian_injective
  have reconstruct : translatedGaussianSites a x y z=Z := by
    rw [eq]
    simp [translatedGaussianSites,x,y,z,a,gaussianSite_siteGaussian]
  refine ⟨⟨o,(x,y,z),reconstruct,?_,?_⟩⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact sub_ne_zero.mpr (fun h => op (inject h).symm)
    · exact sub_ne_zero.mpr (fun h => oq (inject h).symm)
    · exact sub_ne_zero.mpr (fun h => orr (inject h).symm)
    · exact fun h => pq (inject (sub_left_inj.mp h))
    · exact fun h => pr (inject (sub_left_inj.mp h))
    · exact fun h => qr (inject (sub_left_inj.mp h))
  · rw [eq];simp

def fourSetData (Z : Finset Site) (card : Z.card=4) : FourSetData Z :=
  Classical.choice (nonempty_fourSetData Z card)

theorem FourSetData.geometry {Z : Finset Site} (d : FourSetData Z)
    (cyclic : euclideanCyclic Z) (asymmetric : ¬isosceles Z) :
    GeometricAsymmetric (siteGaussian d.anchor) d.triple := by
  refine ⟨gaussianCyclic_of_translated_sites _ _ _ _ (d.reconstruct.symm ▸ cyclic),
    d.distinct,?_⟩
  rw [d.reconstruct]
  exact asymmetric

theorem FourSetData.bounds {Z : Finset Site} (d : FourSetData Z) (R : ℕ)
    (diameter : diameterAtMost Z R) : GaussianChordBounds R d.triple :=
  gaussian_chords_of_diameter _ _ R (d.reconstruct.symm ▸ diameter)

end
end NoFourCircle.Arithmetic
