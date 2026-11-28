import NoFourOnACircleV3_2_ThirdSampler
import NoFourOnACircleV3_2_JointSupport
import Mathlib.Algebra.BigOperators.Field

namespace NoFourCircle.ThirdGraph.History
open FirstDirections FirstSource FirstLineGraph SecondGraph PaperScale SecondMatching
open RootTestVariance TwoColourPopulation NibbleProcess MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 550000

theorem supported {n} (h : ThirdGraph.History n) (w : Window n) (hn : 1≤n)
    (i : (h.layer w hn).Ω) :
    h.G.IsMatching ((h.layer w hn).outcome i) ∧ ∀p∈(h.layer w hn).outcome i,p∈h.base := by
  by_cases ok : h.G.CodegreeCap (codeLimit n)
  · revert i;rw [layer,dif_pos ok]
    rintro ⟨i,j⟩
    refine ⟨branch_matching _ _ _ _ j,?_⟩
    intro p hp;exact (in_draw h.base h.coin h.valid i).subset (in_branch _ _ _ _ j p hp)
  · revert i;rw [layer,dif_neg ok];intro i;exact ⟨⟨by simp [single],by simp [single]⟩,by simp [single]⟩

theorem expected_size {n} (h : ThirdGraph.History n) (w : Window n) (hn : 1≤n)
    (co : h.G.CodegreeCap (codeLimit n)) :
    let S:=intensity n h.D
    let eps:=NibbleScale.scale (B n) (-51000)
    (1-eps)*S*(FractionalClipping.total h.base h.newWeight/h.W-h.base.length*h.failure)≤
      (h.layer w hn).average (fun outcome=>(outcome.length:ℚ)) := by
  let S:=intensity n h.D;let eps:=NibbleScale.scale (B n) (-51000)
  let pop:=h.layer w hn
  have lim : 1≤(B n)^10001:=one_le_pow₀ (show 1≤B n by have:=w.base;omega)
  have per (p : Site n) (hp:p∈h.base.toFinset) :
       (1-eps)*S*(h.newWeight p/h.W-h.failure)≤pop.average (occurs [p]) := by
    have mat : h.G.IsMatching [p]:=⟨by simp,by simp⟩
    have result:=(h.law w hn [p] co mat (by simp) (fun x hx=>by simpa only [List.mem_singleton.mp hx] using List.mem_toFinset.mp hp)
      (show [p].length≤(B n)^10001 from lim)).1
    simpa only [List.length_singleton,pow_one,List.map_singleton,Nibble.product,mul_one] using result
  have all:=Finset.sum_le_sum per
  have count (j : pop.Ω) : (∑p∈h.base.toFinset,occurs [p] (pop.outcome j))=(pop.outcome j).length:=by
    let A:=(pop.outcome j).toFinset
    have sub:A⊆h.base.toFinset:=fun p hp=>List.mem_toFinset.mpr ((h.supported w hn j).2 p (List.mem_toFinset.mp hp))
    have each (p) : occurs [p] (pop.outcome j)=(if p∈A then (1:ℚ) else 0):=by simp [occurs,A]
    simp_rw [each];rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,List.toFinset_card_of_nodup (h.supported w hn j).1.1]
  have rhs : (∑p∈h.base.toFinset,pop.average (occurs [p]))=pop.average (fun o=>(o.length:ℚ)):=by
    unfold Population.average;rw [Finset.sum_comm];simp_rw [←Finset.mul_sum,count]
  have lhs : (∑p∈h.base.toFinset,(1-eps)*S*(h.newWeight p/h.W-h.failure))=
      (1-eps)*S*(FractionalClipping.total h.base h.newWeight/h.W-h.base.length*h.failure):=by
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,List.sum_toFinset _ h.nd,
      Finset.sum_const,List.toFinset_card_of_nodup h.nd,nsmul_eq_mul]
    rfl
  rw [rhs,lhs] at all
  exact all

end
end NoFourCircle.ThirdGraph.History
