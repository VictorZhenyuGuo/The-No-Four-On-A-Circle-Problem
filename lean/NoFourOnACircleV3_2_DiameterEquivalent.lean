import NoFourOnACircleV3_2_ExactCircleFamily
/-! # Equivalence of the square and arbitrary finite-set diameter estimates -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

def translate (t:Site) (Z:Finset Site):=Z.image (fun p=>t+p)

private theorem reverse_move (t:Site) (Z:Finset Site):translate (-t) (translate t Z)=Z:=by
  ext p;simp [translate]

private theorem iso_move {t:Site} {Z:Finset Site} (h:isosceles Z):isosceles (translate t Z):=by
  obtain ⟨x,f,hz,a,b,c,d⟩:=h
  let g:LightTrapezoid.Shape:=⟨t+f.q,t+f.r,t+f.s⟩
  refine ⟨t+x,g,?_,?_,?_,?_,?_⟩
  · rw [←hz];simp [shapeKey,translate,g]
  · simpa [g] using a
  · simpa [g] using b
  · dsimp [g,LightTrapezoid.centerX,LightTrapezoid.centerY] at c ⊢;linear_combination c
  · dsimp [g,LightTrapezoid.centerX,LightTrapezoid.centerY] at d ⊢;omega

private theorem cyclic_move {t:Site} {Z:Finset Site} (h:euclideanCyclic Z):euclideanCyclic (translate t Z):=by
  obtain ⟨a,b,r,ok⟩:=h
  refine ⟨(t.1:ℝ)+a,(t.2:ℝ)+b,r,?_⟩
  intro z hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  simpa [add_sub_add_left_eq_sub] using ok _ hp

theorem move_asymmetric {A B:Finset Site} (t:Site) (host:translate t A⊆B) :
    (asymmetricFour A).card≤(asymmetricFour B).card:=by
  apply Finset.card_le_card_of_injOn (translate t)
  · intro z hz;obtain ⟨pz,cyc,asy⟩:=Finset.mem_filter.mp hz
    obtain ⟨inA,four⟩:=Finset.mem_powersetCard.mp pz
    have eq:(translate t z).card=4:=(Finset.card_image_of_injective _ (add_right_injective t)).trans four
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.image_subset_image inA).trans host,eq⟩,cyclic_move cyc,fun bad=>asy ?_⟩
    simpa only [reverse_move] using (iso_move (t:=-t) bad)
  · intro x _ y _ eq;simpa only [reverse_move] using congrArg (translate (-t)) eq

/-- The exponent and uniformity agree in the two formulations. -/
theorem square_iff_diameter :
    diameterEstimate ↔
    ∀ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀n:ℕ,1≤n→((asymmetric n).card:ℝ)≤C*(n:ℝ)^(4+18/29+ε) :=by
  constructor
  · exact square_count_of_diameter
  · intro law ε ep;obtain ⟨K,kpos,bd⟩:=law ε ep
    let theta:ℝ:=4+18/29+ε
    refine ⟨K*(5:ℝ)^theta,mul_pos kpos (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
    intro D d1 A diam
    by_cases full:A.Nonempty
    · obtain ⟨p,hp⟩:=full
      let M:=⌈D⌉₊;let n:=2*M+1
      let t:Site:=((M:ℤ)-p.1,(M:ℤ)-p.2)
      have dc:D≤(M:ℝ):=Nat.le_ceil _
      have rt:(0:ℝ)≤D:=zero_le_one.trans d1
      have mr:(M:ℝ)<D+1:=Nat.ceil_lt_add_one rt
      have sz:(n:ℝ)≤5*D:=by dsimp only [n];push_cast;linarith only [mr,d1]
      have host:translate t A⊆grid n:=by
        intro z hz;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
        have dist:=diam q hq p hp
        have coords {x y:ℝ} (h:x^2+y^2≤D^2): -D≤x ∧ x≤D:=by
          have val:x^2≤D^2:=by linarith only [h,sq_nonneg y]
          exact abs_le.mp ((sq_le_sq.mp val).trans_eq (abs_of_nonneg rt))
        have bx:=coords dist
        have by':=coords (show ((q.2:ℝ)-p.2)^2+((q.1:ℝ)-p.1)^2≤D^2 from (add_comm ..).le.trans dist)
        have hcoord {x y:ℤ} (v:-D≤(x:ℝ)-y ∧ (x:ℝ)-y≤D):0≤(M:ℤ)-y+x ∧ (M:ℤ)-y+x<n:=by
          have hi:x-y≤(M:ℤ):=by exact_mod_cast v.2.trans dc
          have lo:-(M:ℤ)≤x-y:=by exact_mod_cast (neg_le_neg dc).trans v.1
          dsimp only [n];omega
        have xx:=hcoord bx;have yy:=hcoord by'
        apply Finset.mem_product.mpr
        exact ⟨Finset.mem_image.mpr ⟨((M:ℤ)-p.1+q.1).toNat,Finset.mem_range.mpr (by omega),Int.toNat_of_nonneg xx.1⟩,
          Finset.mem_image.mpr ⟨((M:ℤ)-p.2+q.2).toNat,Finset.mem_range.mpr (by omega),Int.toNat_of_nonneg yy.1⟩⟩
      have sub:=move_asymmetric t host;rw [←geometric_count_family] at sub
      calc
        ((asymmetricFour A).card:ℝ) ≤(asymmetric n).card:=by exact_mod_cast sub
        _ ≤ K*(n:ℝ)^theta:=bd n (by dsimp [n];omega)
        _ ≤ K*(5*D)^theta:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) sz (by dsimp only [theta];linarith only [ep])) kpos.le
        _ = _:=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤5) rt];ring
    · have empty:A=∅:=Finset.not_nonempty_iff_eq_empty.mp full
      subst A;simp [asymmetricFour];positivity

end
end NoFourCircle.SquareDeletion
