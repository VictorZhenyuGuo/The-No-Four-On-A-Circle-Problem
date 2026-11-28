import NoFourOnACircleV3_2_AsymmetricFamily
/-! # Square specialization of the published diameter form of cyclic counting

The statement `diameterEstimate` is a proposition, not an axiom. It records
Lemma 4.1 of Ghosal, Goenka, and Keevash, Discrete Comput. Geom. (2026),
https://doi.org/10.1007/s00454-026-00853-7. Their diameter extension uses
the argument of Huxley and Konyagin. A bound on the circumradius alone
does not give the square specialization below. -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def euclideanCyclic (Z : Finset Site) : Prop :=
  ∃a b r : ℝ,∀z∈Z,((z.1:ℝ)-a)^2+((z.2:ℝ)-b)^2=r

/-- Two distinct parallel chords with distinct midpoints on a common
perpendicular line, stated with the actual edge displacement. -/
def isosceles (Z : Finset Site) : Prop :=
  ∃ x : Site,∃f:LightTrapezoid.Shape,shapeKey (x,f)=Z ∧
    (f.q.1≠x.1 ∨ f.q.2≠x.2) ∧
    (f.q.1-x.1)*(f.s.2-f.r.2)=(f.q.2-x.2)*(f.s.1-f.r.1) ∧
    (f.q.1-x.1)*LightTrapezoid.centerX x f+(f.q.2-x.2)*LightTrapezoid.centerY x f=0 ∧
    (LightTrapezoid.centerX x f≠0 ∨ LightTrapezoid.centerY x f≠0)

def asymmetricFour (A:Finset Site) := (A.powersetCard 4).filter (fun Z=>euclideanCyclic Z ∧ ¬isosceles Z)

def diameterAtMost (A:Finset Site) (D:ℝ):Prop :=
  ∀p∈A,∀q∈A,((p.1:ℝ)-q.1)^2+((p.2:ℝ)-q.2)^2≤D^2

def diameterEstimate : Prop :=
  ∀ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀(D:ℝ),1≤D→∀A:Finset Site,diameterAtMost A D →
    ((asymmetricFour A).card:ℝ)≤C*D^(4+18/29+ε)

private theorem inside {n} {x:Site} (h:x∈grid n):LightTrapezoid.InSquare n x:=by
  obtain ⟨a,ha,ea⟩:=Finset.mem_image.mp (Finset.mem_product.mp h).1
  obtain ⟨b,hb,eb⟩:=Finset.mem_image.mp (Finset.mem_product.mp h).2
  have a':=Finset.mem_range.mp ha;have b':=Finset.mem_range.mp hb
  change (a:ℤ)=x.1 at ea;change (b:ℤ)=x.2 at eb
  unfold LightTrapezoid.InSquare;omega

theorem board_diameter (n:ℕ):diameterAtMost (grid n) (2*n):=by
  intro p hp q hq
  obtain ⟨p1,p2,p3,p4⟩:=inside hp;obtain ⟨q1,q2,q3,q4⟩:=inside hq
  have coord (x y:ℤ) (x0:0≤x) (xn:x<(n:ℤ)) (y0:0≤y) (yn:y<(n:ℤ)):((x:ℝ)-y)^2≤(n:ℝ)^2:=by
    have lo:-(n:ℝ)≤(x:ℝ)-y:=by exact_mod_cast (by omega : -(n:ℤ)≤x-y)
    have hi:(x:ℝ)-y≤n:=by exact_mod_cast (by omega : x-y≤(n:ℤ))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  nlinarith only [coord _ _ p1 p2 q1 q2,coord _ _ p3 p4 q3 q4,sq_nonneg (n:ℝ)]

theorem euclidean_of_onCircle {Z} (h:onCircle Z):euclideanCyclic Z:=by
  obtain ⟨p,q,r,s,⟨v,vz,hq,hr,hs⟩,rfl⟩:=h
  let a:ℝ:=-(v.x:ℝ)/(2*v.z);let b:ℝ:=-(v.y:ℝ)/(2*v.z)
  let rad:=(p.x-a)^2+(p.y-b)^2
  refine ⟨a,b,rad,?_⟩
  have z0:(v.z:ℝ)≠0:=by exact_mod_cast vz
  have pointwise (z:GridPoint) (hs:liftDot v (liftDifference p z)=0) :
      ((z.x:ℝ)-a)^2+((z.y:ℝ)-b)^2=rad:=by
    unfold liftDot liftDifference at hs
    have h:(v.x:ℝ)*(z.x-p.x)+(v.y:ℝ)*(z.y-p.y)+(v.z:ℝ)*(z.x*z.x+z.y*z.y-(p.x*p.x+p.y*p.y))=0:=by exact_mod_cast hs
    dsimp only [rad,a,b];field_simp
    linear_combination (4*(v.z:ℝ))*h
  intro z hz
  change z∈([p,q,r,s].map loc).toFinset at hz
  simp only [List.mem_toFinset,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h <;> subst z
  · rfl
  · exact pointwise q hq
  · exact pointwise r hr
  · exact pointwise s hs

private theorem primitive_parallel (X Y V W:ℤ) (nz:X≠0 ∨ Y≠0) (cross:X*W=Y*V) :
  ∃a b u v : ℤ,Int.gcd a b=1 ∧ u≠0 ∧ X=u*a ∧ Y=u*b ∧ V=v*a ∧ W=v*b :=by
  by_cases z:X=0
  · subst X;have yn:Y≠0:=nz.resolve_left (by simp)
    have v0:V=0:=by rcases mul_eq_zero.mp ((zero_mul W).symm.trans cross).symm with k|k;exact (yn k).elim;exact k
    exact ⟨0,1,Y,W,by decide,yn,by simp,by simp,by simp [v0],by simp⟩
  · let g:ℤ:=Int.gcd X Y;let a:=X/g;let b:=Y/g
    have eqx:g*a=X:=Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
    have eqy:g*b=Y:=Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
    have ne:g≠0:=by intro k;rw [k,zero_mul] at eqx;exact z eqx.symm
    have prim:Int.gcd a b=1:=Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left z
    have cr:a*W=b*V:=by apply mul_left_cancel₀ ne;rw [←mul_assoc,←mul_assoc,eqx,eqy,cross]
    let c:=Int.gcdA a b;let d:=Int.gcdB a b
    have bez:(1:ℤ)=a*c+b*d:=by simpa only [prim,Nat.cast_one] using Int.gcd_eq_gcd_ab a b
    refine ⟨a,b,g,c*V+d*W,prim,ne,eqx.symm,eqy.symm,?_,?_⟩
    · linear_combination V*bez-d*cr
    · linear_combination W*bez+c*cr

theorem hasBases_of_isosceles {n Z} (sub:Z⊆grid n) (h:isosceles Z) :hasBases n Z:=by
  obtain ⟨x,f,eq,nz,along,mid,ne⟩:=h
  obtain ⟨a,b,u,v,cop,nn,ex,ey,ev,ew⟩:=primitive_parallel _ _ _ _ (by rcases nz with h|h;exact Or.inl (sub_ne_zero.mpr h);exact Or.inr (sub_ne_zero.mpr h)) along
  have perp:a*LightTrapezoid.centerX x f+b*LightTrapezoid.centerY x f=0:=by
    apply (mul_eq_zero.mp (show u*(a*LightTrapezoid.centerX x f+b*LightTrapezoid.centerY x f)=0 from by rw [mul_add,←mul_assoc,←mul_assoc,←ex,←ey,mid])).resolve_left nn
  have membership (p:Site) (hp:p∈shapeKey (x,f)):LightTrapezoid.InSquare n p:=inside (sub (eq ▸hp))
  refine ⟨(x,f),eq,a,b,cop,membership _ (by simp [shapeKey]),membership _ (by simp [shapeKey]),
    membership _ (by simp [shapeKey]),membership _ (by simp [shapeKey]),⟨u,v,nn,ex,ey,ev,ew⟩,perp,ne⟩

theorem square_subset_asymmetricFour (n:ℕ) : asymmetric n⊆asymmetricFour (grid n):=by
  intro z hz;obtain ⟨mem,circ,nb⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨mem,euclidean_of_onCircle circ,fun sym=>nb (hasBases_of_isosceles (Finset.mem_powersetCard.mp mem).1 sym)⟩

theorem square_count_of_diameter (law:diameterEstimate) (ε:ℝ) (ep:0<ε) :∃C:ℝ,0<C ∧
    ∀n:ℕ,1≤n→((asymmetric n).card:ℝ)≤C*(n:ℝ)^(4+18/29+ε):=by
  obtain ⟨K,K0,k⟩:=law ε ep
  let t:ℝ:=4+18/29+ε
  refine ⟨K*(2:ℝ)^t,mul_pos K0 (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro n hn
  have le:((asymmetric n).card:ℝ)≤(asymmetricFour (grid n)).card:=by exact_mod_cast Finset.card_le_card (square_subset_asymmetricFour n)
  have n1:(1:ℝ)≤n:=by exact_mod_cast hn
  have m:=k (2*n) (by linarith only [n1]) (grid n) (board_diameter n)
  apply (le.trans m).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)];ring

end
end NoFourCircle.SquareDeletion
