import NoFourOnACircleV3_2_RestrictedAlteration
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open FirstLineGraph FirstDirections FirstSource PaperScale TwoColourPopulation ThirdGraph JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable

theorem restricted_select {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    let P:=actualUnion E w ds;let A:=restrictedFamily n (R n)
    ∃W,admissibleRestricted n W ∧ P.average (fun S=>(S.card:ℚ))-(∑Z∈A,P.average (fun S=>event S Z))≤W.card := by
  intro P A
  let pay:=fun S : Finset ThirdLayer.Site=>(S.card:ℚ)-((A.filter (fun Z=>Z⊆S)).card:ℚ)
  have id (S : Finset ThirdLayer.Site) : (∑Z∈A,event S Z)=((A.filter (fun Z=>Z⊆S)).card:ℚ):=by simp [event]
  have exp : P.average (fun S=>(S.card:ℚ))-(∑Z∈A,P.average (fun S=>event S Z))=P.average pay:=by
    unfold Population.average;rw [Finset.sum_comm (s:=A),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro j _
    rw [←Finset.mul_sum,id,←mul_sub]
  have non : (Finset.univ : Finset P.Ω).Nonempty:=by
    by_contra h
    have full:=P.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at full
    norm_num at full
  obtain ⟨j,_,best⟩:=Finset.exists_max_image Finset.univ (fun j=>pay (P.outcome j)) non
  have ge : P.average pay≤pay (P.outcome j):=by
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i hi=>mul_le_mul_of_nonneg_left (best i hi) (P.nonneg i))
    rwa [←Finset.sum_mul,P.total,one_mul] at sum
  obtain ⟨W,subset,count,clean⟩:=remove_one (P.outcome j) A
  refine ⟨W,⟨subset.trans (union_board E w ds j),?_⟩,?_⟩
  · intro Z sub four bad
    have haveZ:=restricted_cover E w ds j Z four (sub.trans subset) bad
    exact clean Z haveZ (Finset.card_pos.mp (by omega)) sub
  · rw [exp]
    apply ge.trans
    dsimp only [pay];apply (sub_le_iff_le_add).mpr
    have ct : (P.outcome j).card≤W.card+(A.filter (fun Z=>Z⊆P.outcome j)).card:=by omega
    exact_mod_cast ct

/-- The restricted extremal number maximizes over subsets with no collinear
four-set and no isosceles trapezoid. -/
def FRestricted (n : ℕ) : ℕ:=((grid n).powerset.filter (admissibleRestricted n)).sup Finset.card

theorem restricted_le_max {n} {S : Finset ThirdLayer.Site} (ok : admissibleRestricted n S) :
    S.card≤FRestricted n:=Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ok.1,ok⟩)

theorem restricted_max_le {n b} (bound : ∀S,admissibleRestricted n S→S.card≤b) : FRestricted n≤b:=by
  apply Finset.sup_le;intro S hs;exact bound S (Finset.mem_filter.mp hs).2

end
end NoFourCircle.SquareDeletion
