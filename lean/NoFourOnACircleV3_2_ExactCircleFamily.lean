import NoFourOnACircleV3_2_DiameterCounting

/-! # Equality of the physical and Euclidean asymmetric quadrilateral families -/
namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A consistent rational two-column linear system has a solution with a
single integer denominator. The zero- and one-dimensional ranks are included. -/
private theorem clear_linear {ι:Type} (A B C:ι→ℤ) (a b:ℝ)
    (eq:∀i,(A i:ℝ)*a+(B i:ℝ)*b=C i) :
    ∃x y d:ℤ,d≠0 ∧ ∀i,x*A i+y*B i=d*C i:=by
  by_cases rank : ∃u v,A u*B v-B u*A v≠0
  · obtain ⟨u,v,ind⟩:=rank
    let d:=A u*B v-B u*A v;let x:=C u*B v-B u*C v;let y:=A u*C v-C u*A v
    have ex:(x:ℝ)=d*a:=by dsimp [x,d];push_cast;linear_combination (B u:ℝ)*eq v-(B v:ℝ)*eq u
    have ey:(y:ℝ)=d*b:=by dsimp [y,d];push_cast;linear_combination (A v:ℝ)*eq u-(A u:ℝ)*eq v
    refine ⟨x,y,d,ind,fun i=>?_⟩
    exact_mod_cast (show (x:ℝ)*A i+(y:ℝ)*B i=(d:ℝ)*C i from by rw [ex,ey];linear_combination (d:ℝ)*eq i)
  · push_neg at rank
    by_cases active:∃u,A u≠0
    · obtain ⟨u,d⟩:=active
      refine ⟨C u,0,A u,d,fun i=>?_⟩
      have det:(A u:ℝ)*B i-(B u:ℝ)*A i=0:=by exact_mod_cast rank u i
      exact_mod_cast (show (C u:ℝ)*A i+(0:ℝ)*B i=(A u:ℝ)*C i from by
        linear_combination (A u:ℝ)*eq i-(A i:ℝ)*eq u-b*det)
    · push_neg at active
      by_cases any:∃u,B u≠0
      · obtain ⟨u,good⟩:=any
        refine ⟨0,C u,B u,good,fun i=>?_⟩
        have q:=eq i;have v:=eq u;rw [active i] at q;rw [active u] at v
        exact_mod_cast (show (0:ℝ)*A i+(C u:ℝ)*B i=(B u:ℝ)*C i from by
          push_cast at q v;linear_combination (B u:ℝ)*q-(B i:ℝ)*v)
      · push_neg at any
        exact ⟨0,0,1,by decide,fun i=>by have h:=eq i;simp only [active,any,Int.cast_zero,zero_mul,add_zero] at h;simp;exact_mod_cast h⟩

theorem onCircle_of_euclidean {Z:Finset Site} (size:Z.card=4) (cyc:euclideanCyclic Z) : onCircle Z:=by
  obtain ⟨a,b,r,circ⟩:=cyc
  obtain ⟨p,q,u,v,_,_,_,_,_,_,id⟩:=Finset.card_eq_four.mp size
  let A (s:Z):ℤ:=s.val.1-p.1
  let B (s:Z):ℤ:=s.val.2-p.2
  let C (s:Z):ℤ:=s.val.1*s.val.1+s.val.2*s.val.2-(p.1*p.1+p.2*p.2)
  have pz:p∈Z:=by simp [id]
  have sys (s:Z):(A s:ℝ)*(2*a)+(B s:ℝ)*(2*b)=C s:=by
    dsimp only [A,B,C];push_cast
    linear_combination circ p pz-circ s.val s.prop
  obtain ⟨x,y,d,nd,h⟩:=clear_linear A B C (2*a) (2*b) sys
  have line (z:Site) (hz:z∈Z):liftDot ⟨-x,-y,d⟩ (liftDifference (point p) (point z))=0:=by
    have eq:=h ⟨z,hz⟩;dsimp [A,B,C] at eq;dsimp [liftDifference,liftDot,point];linear_combination -eq
  refine ⟨point p,point q,point u,point v,⟨⟨-x,-y,d⟩,nd,line q (by simp [id]),line u (by simp [id]),line v (by simp [id])⟩,?_⟩
  rw [id]
  change ([p,q,u,v]:List Site).toFinset={p,q,u,v}
  simp

theorem isosceles_of_bases {n Z} (h:hasBases n Z):isosceles Z:=by
  obtain ⟨⟨x,f⟩,eq,a,b,cop,_,_,_,_,⟨u,v,un,xq,yq,xs,ys⟩,mid,ne⟩:=h
  have an : a≠0 ∨ b≠0:=by by_contra! both;simp [both.1,both.2] at cop
  refine ⟨x,f,eq,?_,?_,?_,ne⟩
  · rcases an with ia|ib
    · exact Or.inl (fun h=>mul_ne_zero un ia (xq.symm.trans (sub_eq_zero.mpr h)))
    · exact Or.inr (fun h=>mul_ne_zero un ib (yq.symm.trans (sub_eq_zero.mpr h)))
  · rw [xq,yq,xs,ys];ring
  · rw [xq,yq];linear_combination u*mid

theorem geometric_count_family (n:ℕ) : asymmetric n=asymmetricFour (grid n):=by
  apply Finset.Subset.antisymm (square_subset_asymmetricFour n)
  intro z hz;obtain ⟨board,circ,no⟩:=Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨board,onCircle_of_euclidean (Finset.mem_powersetCard.mp board).2 circ,fun bases=>no (isosceles_of_bases bases)⟩

end
end NoFourCircle.SquareDeletion
