import NoFourOnACircleV3_2_AxisProjectionCap
import NoFourOnACircleV3_2_FrozenLoadCap
import NoFourOnACircleV3_2_ThirdReferenceMass
import NoFourOnACircleV3_2_PartnerLoadRead

/-! # Degree capacity of every physical bisector in the third matching -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstDirections FirstLineGraph PaperScale
open RootTestGeometry RootTestVariance JointPattern.Grid PaperPattern.Rejection AxisAssignments AxisAssignments.AllLine
open SpecialProjection MergedRootLines FixedOrder LineMarkCalculus LineRecords
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem ordinary_ratio {c n} (E : Construction c n) (i:SecondGraph.Dir (R n)) (s:ℤ)
    (sp:special (direction (R n) i)=false) :
    let b:=direction (R n) i;let h:=height b
    2*(model E).pairDensity (commonAxis i s)≤min 1 (8/(h:ℚ)^2)+2/(n:ℚ):=by
  intro b h;let d:=point b;have h2:2≤h:=ordinary_height' (List.get_mem (inventory (R n)) i) sp
  have np:(0:ℚ)<n:=by exact_mod_cast E.positive
  have hh:(0:ℚ)<(h:ℚ)^2:=pow_pos (by exact_mod_cast (by omega : 0<h)) _
  have nc:h^2≤ReflectionCount.norm d:=by
    dsimp [h,ReflectionCount.norm,d,height,point]
    rcases le_total b.1.natAbs b.2.natAbs with ab|ba
    · rw [max_eq_right ab];omega
    · rw [max_eq_left ba];omega
  have ratio:(2*(n-1)/ReflectionCount.norm d)*h^2≤2*n:=
    ((Nat.mul_le_mul_left _ nc).trans (Nat.div_mul_le_self ..)).trans (by omega)
  have ord:=ReflectionCount.ordinary_pairs n d s (Finset.mem_filter.mp (direction_mem (R n) i)).2.2
  have mass:(pairs n d s).length*h^2≤n*(2*n+h^2):=by
    calc _ ≤ (n*(2*(n-1)/ReflectionCount.norm d+1))*h^2:=Nat.mul_le_mul_right _ ord
         _ = n*((2*(n-1)/ReflectionCount.norm d)*h^2+h^2):=by ring
         _ ≤ _:=Nat.mul_le_mul_left _ (Nat.add_le_add_right ratio _)
  have realMass:((pairs n d s).length:ℚ)*(h:ℚ)^2≤(n:ℚ)*(2*n+(h:ℚ)^2):=by exact_mod_cast mass
  have hh2:(2:ℚ)≤h:=by exact_mod_cast h2
  have lead:4/(h:ℚ)^2≤min 1 (8/(h:ℚ)^2):=le_min ((div_le_one hh).mpr (by nlinarith only [hh2,sq_nonneg ((h:ℚ)-2)])) (div_le_div_of_nonneg_right (by norm_num) hh.le)
  apply le_trans _ (add_le_add lead (le_refl (2/(n:ℚ))))
  rw [pair_density_exact,←mul_div_assoc]
  change (2*((pairs n d s).length:ℚ))/(n:ℚ)^2≤_
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  apply (le_of_mul_le_mul_right ?_ hh)
  have id:(4/(h:ℚ)^2+2/(n:ℚ))*(n:ℚ)^2*(h:ℚ)^2=2*(n:ℚ)*(2*n+(h:ℚ)^2):=by field_simp;ring
  rw [id];linarith only [realMass]

theorem axis_capacity {c n} (E : Construction c n) (w:MomentPaperWindow E) (i:SecondGraph.Dir (R n)) (s:ℤ) :
    let b:=direction (R n) i
    (model E).axisReference b (commonAxis i s)≤min 1 (8/(height b:ℚ)^2)+2/(n:ℚ):=by
  intro b;let m:=model E;let a:=commonAxis i s
  let P:=reflectedPairs (grid n) (aligned b) a
  have hd:b∈m.dirs:=List.get_mem (inventory (R n)) i
  rw [reference_sum (model E) n b _ (Finset.nodup_toList _) (Finset.toList_toFinset _)]
  change (∑z∈P,referenceWeight m b z)/(n:ℚ)^2≤_
  cases sp:special b with
  | false=>
    have each (z) (hz:z∈P):referenceWeight m b z≤2:=by
      have hp:=((mem_pairs ..).mp hz).1
      have a:=mul_le_mul_of_nonneg_left (ordinary_partner_le E w b z.1 hp hd sp false z.2) w.first.1
      have b':=mul_le_mul_of_nonneg_left (ordinary_partner_le E w b z.1 hp hd sp true z.2) w.second.1
      change E.α*(model E).reference z.1 (.partner b false z.2)+E.β*(model E).reference z.1 (.partner b true z.2)≤2
      linarith only [a,b',w.first.2,w.second.2]
    have h:=Finset.sum_le_sum each
    rw [Finset.sum_const,nsmul_eq_mul] at h
    let X:=reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a
    have sub:P⊆X:=by
      intro z hz;obtain ⟨p,q,ne,al,ax⟩:=(mem_pairs ..).mp hz
      exact (mem_pairs ..).mpr ⟨p,q,ne,List.any_eq_true.mpr ⟨point b,List.mem_map.mpr ⟨b,hd,rfl⟩,al⟩,ax⟩
    have sz:(P.card:ℚ)≤X.card:=by exact_mod_cast Finset.card_le_card sub
    have q:2*m.pairDensity a≤_:=ordinary_ratio E i s sp
    apply le_trans _ q;change _≤2*((X.card:ℚ)/(n:ℚ)^2)
    rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (sq_nonneg _);linarith only [h,sz]
  | true=>
    have kp:=((special_order E).mem_iff).mp (List.mem_filter.mpr ⟨hd,sp⟩)
    obtain ⟨e,_,be⟩:=List.mem_map.mp kp
    have eq:point b=dir e:=(congrArg point be).symm
    let f (z:Chord):=partnerDensity E (point b) (point z.1) (point z.2)
    let C:=m.compensate a
    have cap:=vacancy_cap_bounds _ _ (w.trial a).2 (projection_dominates E i s e eq w.first w.second)
    have nn:0≤C:=cap.1.le
    have each (z) (hz:z∈P):2*referenceWeight m b z≤C*f z:=by
      obtain ⟨hp,hu,off,al,ax⟩:=(mem_pairs ..).mp hz
      have mem:z.2∈m.line b z.1:=List.mem_filter.mpr ⟨Finset.mem_toList.mpr hu,al⟩
      have t:=partner_intensity E b z.1 hd sp mem
      have f0:=special_partner_le E w b z.1 hp hd sp false z.2 off.symm
      have f1:=special_partner_le E w b z.1 hp hd sp true z.2 off.symm
      dsimp only at f0 f1
      simp only [Bool.false_eq_true,if_false,if_true] at f0 f1
      rw [ax] at f0 f1
      dsimp only at t
      change 2*(E.α*(model E).reference z.1 (.partner b false z.2)+E.β*(model E).reference z.1 (.partner b true z.2))≤C*f z
      change _=f z at t
      rw [←t]
      dsimp only [C,m]
      nlinarith only [mul_le_mul_of_nonneg_left f0 w.first.1,mul_le_mul_of_nonneg_left f1 w.second.1]
    have item:=Finset.sum_le_sum each
    rw [←Finset.mul_sum,←Finset.mul_sum] at item
    have scaled:=div_le_div_of_nonneg_right item (sq_nonneg (n:ℚ))
    have bound:=mul_le_mul_of_nonneg_left (chord_projection E w.first w.second i s e eq) nn
    have endcap:C*(projected E a/2)≤1:=cap.2.2.2.2
    have pos:0≤2/(n:ℚ):=by positivity
    have h1:height b=1:=of_decide_eq_true sp
    rw [h1];norm_num
    change C*((∑z∈P,f z)/(n:ℚ)^2)≤C*projected E a at bound
    rw [mul_div_assoc,mul_div_assoc] at scaled
    linarith only [scaled,bound,endcap,pos]

end
end NoFourCircle.ThirdLayer.SquareReference
