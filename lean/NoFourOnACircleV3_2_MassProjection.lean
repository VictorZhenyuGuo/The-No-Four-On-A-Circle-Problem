import NoFourOnACircleV3_2_SpecialLineMean
import NoFourOnACircleV3_2_ProjectedSquare

/-! # Aggregating the root deficits over the physical special bisectors -/
namespace NoFourCircle.SpecialProjection
open SpecialRanks RootTestGeometry RootTestVariance JointPattern.Grid PaperPattern.Rejection
open AxisAssignments AxisAssignments.AllLine ThirdLayer ThirdLayer.SquareReference TwoColourPopulation
open ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer FirstSource FirstDirections FirstLineGraph PaperScale
open ThirdLayer.MergedRootLines
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def lostGate {c n} (E : Construction c n) (a : Axis):ℚ:=1-(model E).compensate a*(1-(model E).occupancy a)

theorem label_charge {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1) (e : Key) (s : ℕ)
    (hs:(model E).occupancy (squareAxis n e s)≤1) :
    let A:=squareAxis n e s
    0≤lostGate E A ∧ projected E A*lostGate E A=max (projected E A+2*(model E).occupancy A-2) 0 :=by
  intro A;obtain ⟨i,hi⟩:=key_index E e
  have ax : A=commonAxis i (label n e s):=by unfold A squareAxis commonAxis;rw [hi]
  have dom:=projection_dominates E i (label n e s) e hi α β;rw [←ax] at dom
  have bound:=vacancy_cap_bounds _ _ hs dom
  have eq : lostGate E A=1-(1-(model E).occupancy A)/capDen ((model E).occupancy A) (projected E A):=by
    unfold lostGate;change 1-(1/capDen ((model E).occupancy A) (projected E A))*(1-(model E).occupancy A)=_;ring
  rw [eq];exact ⟨by have h:=bound.2.2.2.1;change (1-(model E).occupancy A)*(1/_)≤1 at h;rw [one_div,←div_eq_mul_inv] at h;linarith only [h],capDefect _ _ dom⟩

private theorem polar_label {n} (e:Key) (p q:GridPoint) (hp:p∈squarePoints n) (hq:q∈lineSites n (dir e) p) :
    ∃s∈Finset.range (2*n-1),Pools.polar (dir e) p q=label n e s :=by
  have base:p∈lineSites n (dir e) p:=List.mem_filter.mpr ⟨hp,by simp [parallel]⟩
  let N:=size n e (address n e p)
  have bound:N≤n:=(coord_size n e hp).symm.trans_le (line_choice_count p (dir e) (dir_nonzero e))
  have lim (z) (hz:z∈lineSites n (dir e) p) : rankOn n e z<N:=by rw [←coord_rank n e hp hz,show N=(lineSites n (dir e) p).length from (coord_size n e hp).symm];exact List.idxOf_lt_length_of_mem hz
  let s:=rankOn n e p+rankOn n e q+(n-N)
  refine ⟨s,Finset.mem_range.mpr (by have a:=lim p base;have b:=lim q hq;dsimp only [s];omega),?_⟩
  apply (rank_polar n e hp (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) s).mpr
  dsimp only [s];change _=_-(↑(n-N):ℤ);push_cast;ring

private theorem physical_bisector {c n} (E : Construction c n) (e : Key) (p q : GridPoint) (hp:p∈squarePoints n) (hq:q∈lineSites n (dir e) p) (ne:q≠p):
    ProbeGraph.axisOf (loc p) (loc q)=Pools.axis (dir e) (Pools.polar (dir e) p q) :=by
  obtain ⟨i,di⟩:=key_index E e
  have t:=MomentVacancy.pair_character i (Pools.polar (dir e) p q) p q hp (List.mem_filter.mp hq).1
  rw [di] at t
  apply (t.mp ?_).2
  apply List.mem_flatMap.mpr;refine ⟨p,hp,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,decide_eq_true ⟨ne,?_,rfl⟩⟩,rfl⟩⟩
  have g:=of_decide_eq_true (List.mem_filter.mp hq).2;unfold parallel at g ⊢;linarith

private theorem total_physical {c n} (E : Construction c n) (d p : Site) (f:Site→ℚ):
    FractionalClipping.total ((model E).line d p) f=∑q∈(lineSites n (point d) (point p)).toFinset,f (loc q) := by
  rw [total_line_sum,Finset.sum_coe_sort (FrozenLine.line n (point d) (point p)) (fun z=>f (loc z))];rfl

theorem direction_charge {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1)
    (trial:∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) (e:Key) :
    (∑p∈grid n,lineLoss E (loc (dir e)) p)≤(n:ℚ)*excess E e :=by
  let d:=dir e;let S:=Finset.range (2*n-1);let A:=squareAxis n e
  let L (p:Site):=(lineSites n d (point p)).toFinset
  let v (p:Site) (q:GridPoint):=partnerDensity E d (point p) q
  let b (p:Site) (q:GridPoint) (s:ℕ):=if Pools.polar d (point p) q=label n e s then v p q else 0
  let g (s:ℕ):=lostGate E (A s)
  have gate (s):0≤g s:=(label_charge E α β e s (trial _).2).1
  have vp (p q):0≤v p q:=(mul_nonneg (mul_nonneg α.1 β.1) (grid_kernel_bounds n E.width ..).1).trans (partner_lower E d (point p) q (dir_nonzero e) α β)
  have bp (p q s):0≤b p q s:=by unfold b;split;exact vp ..;exact le_rfl
  have single (p) (hp:p∈grid n) (q) (hq:q∈L p):
      (1-survive (model E) p (loc q))*v p q≤∑s∈S,b p q s*g s :=by
    obtain ⟨s,hs,on⟩:=polar_label e (point p) q (grid_point hp) (List.mem_toFinset.mp hq)
    have le: b p q s*g s≤∑j∈S,b p q j*g j:=Finset.single_le_sum (fun j _=>mul_nonneg (bp p q j) (gate j)) hs
    by_cases ne:q=point p
    · subst q;rw [show loc (point p)=p from rfl];simp [survive];exact (mul_nonneg (bp p _ s) (gate s)).trans le
    · have ax:=physical_bisector E e (point p) q (grid_point hp) (List.mem_toFinset.mp hq) ne
      have off:loc q≠p:=fun z=>ne (congrArg point z)
      change ProbeGraph.axisOf p (loc q)=_ at ax;rw [on] at ax
      change ProbeGraph.axisOf p (loc q)=A s at ax;rw [survive,if_neg off,ax]
      unfold b at le;rw [if_pos on] at le;exact (mul_comm _ _).le.trans le
  have n0:(0:ℚ)<n:=by exact_mod_cast E.positive
  have block (s): (∑p∈grid n,∑q∈L p,b p q s)=(n:ℚ)^2*projected E (A s):=by
    rw [projected_block];have e : (∑p∈grid n,∑q∈L p,b p q s)=∑p∈grid n,((lineSites n d (point p)).map (fun q=>b p q s)).sum :=
      Finset.sum_congr rfl (fun p _=>List.sum_toFinset _ ((gridRows_nodup n 0 n).sublist List.filter_sublist))
    rw [e];change _= (n:ℚ)^2*(_/(n:ℚ)^2);field_simp;rfl
  change (∑p∈grid n,FractionalClipping.total _ _/(n:ℚ))≤_
  simp_rw [total_physical,div_eq_mul_inv];rw [←Finset.sum_mul,←div_eq_mul_inv]
  apply (div_le_iff₀ n0).mpr
  apply (Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum (single p hp))).trans_eq
  simp only [Finset.sum_comm (s:=L _) (t:=S),Finset.sum_comm (s:=grid n) (t:=S),←Finset.sum_mul,block,mul_assoc]
  change _= (n:ℚ)*(((List.range (2*n-1)).map _).sum*n)
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp_rw [show ∀s,projected E (A s)*g s=max (projected E (A s)+2*(model E).occupancy (A s)-2) 0 from fun s=>(label_charge E α β e s (trial _).2).2]
  rw [←Finset.mul_sum];ring

end
end NoFourCircle.SpecialProjection
