import NoFourOnACircleV3_2_SortedLine
import NoFourOnACircleV3_2_SpecialBase

namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.ThirdSpread RootTestGeometry LightTrapezoid JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

theorem light_line_safe {n R} (hr : 1≤R) (Z : Finset ThirdLayer.Site) (hz : Z∈lightLines n R) : nonSpecial Z:=by
  obtain ⟨mem,z,eq,h,high,_,sp⟩:=Finset.mem_filter.mp hz
  obtain ⟨_,_,_,_,pq,qr,rs,colQ,colR,ht⟩:=sp
  have board:=(Finset.mem_powersetCard.mp mem).1
  have pZ : z.p∈Z:=eq ▸ (by simp [colKey] : z.p∈colKey z)
  have sZ : z.s∈Z:=eq ▸ (by simp [colKey] : z.s∈colKey z)
  let d:=CollinearEnumeration.reducedDirection z.p z.s
  let g:ℤ:=Int.gcd (z.s.1-z.p.1) (z.s.2-z.p.2)
  obtain ⟨_,cop,gx,gy,gp,_⟩:=normal_data z.p z.s (board pZ) (board sZ) (by omega)
  have area (p : ThirdLayer.Site) (hp : p∈Z) : d.1*(p.2-z.p.2)=d.2*(p.1-z.p.1):=by
    apply mul_left_cancel₀ gp.ne'
    change g*(d.1*(p.2-z.p.2))=g*(d.2*(p.1-z.p.1))
    rw [←mul_assoc,←mul_assoc,gx,gy]
    rw [←eq] at hp;simp only [colKey,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · ring
    · exact sub_eq_zero.mp colQ
    · exact sub_eq_zero.mp colR
    · ring
  intro p hp q hq ne e par
  have along : d.1*(q.2-p.2)=d.2*(q.1-p.1):=by linear_combination area q hq-area p hp
  have hA:=(cross_eq e p q).mp par
  have delta : q.1-p.1≠0 ∨ q.2-p.2≠0:=by by_contra! allz;apply ne;apply Prod.ext <;> omega
  have vanish : (crossingDir e).A d.1 d.2=0:=by
    cases e <;> simp only [crossingDir,Special.A] at hA ⊢
    · have yy:q.2-p.2=0:=by omega
      have xx:=delta.resolve_right (not_not.mpr yy)
      rw [yy,mul_zero] at along;have b:=(mul_eq_zero.mp along.symm).resolve_right xx;omega
    · have yy:=delta.resolve_left (not_not.mpr hA)
      rw [hA,mul_zero] at along;exact (mul_eq_zero.mp along).resolve_right yy
    · have e:q.1-p.1=q.2-p.2:=by omega
      have yy:q.2-p.2≠0:=by omega
      rw [e] at along;exact sub_eq_zero.mpr (mul_right_cancel₀ yy along)
    · have e:q.1-p.1= -(q.2-p.2):=by omega
      have yy:q.2-p.2≠0:=by omega
      rw [e,mul_neg] at along
      exact (mul_eq_zero.mp (show (d.1+d.2)*(q.2-p.2)=0 by linear_combination along)).resolve_right yy
  have low:=primitive_special _ cop vanish
  change LightTrapezoid.height d.1 d.2=h at ht
  exact (not_lt_of_ge (show R≥LightTrapezoid.height d.1 d.2 from low.trans hr)) (ht.symm ▸ high)

end
end NoFourCircle.SquareDeletion
