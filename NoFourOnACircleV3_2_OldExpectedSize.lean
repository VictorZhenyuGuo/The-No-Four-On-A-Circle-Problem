import NoFourOnACircleV3_2_MomentDiscrepancies

/-! # Expected size of the union of the first two matchings on the moment probability space -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter FrozenLine TwoColourPopulation PaperScale FirstDirections JointPattern.Grid
open ThirdLayer.PopulationTransfer FirstSource BandwidthImplementation RootTestGeometry RootTestVariance RowConditional
noncomputable section
attribute [local instance] Classical.propDecidable

theorem old_size_identity {c n} (E : Construction c n) :
    E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))=
      ∑p∈(squarePoints n).toFinset,(E.prob [p] []+E.prob [] [p]) := by
  let B:=(squarePoints n).toFinset
  have eq (i : E.population.Ω) : let S:=E.population.outcome i
      ((S.1.toFinset∪S.2.toFinset).card:ℚ)=
        ∑p∈B, ((if p∈S.1 then 1 else 0)+(if p∈S.2 then 1 else 0):ℚ) := by
    intro S
    have ok:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support i
    change PaperCompatible n (R n) S.1.toFinset S.2.toFinset at ok
    have amount (A : List GridPoint) (h : A.toFinset⊆B) :
        (∑p∈B,(if p∈A then 1 else 0:ℚ))=A.toFinset.card:=by
      have eqB : B.filter (fun p=>p∈A)=A.toFinset:=by
        ext p;simp only [Finset.mem_filter,List.mem_toFinset]
        exact ⟨And.right,fun ha=>⟨h (List.mem_toFinset.mpr ha),ha⟩⟩
      rw [←Finset.sum_filter,eqB];simp
    rw [Finset.card_union_of_disjoint ok.1,Finset.sum_add_distrib,amount _ ok.2.1.1,
      amount _ ok.2.2.1.1,Nat.cast_add]
  unfold Population.average Construction.prob
  simp only [Population.average]
  simp_rw [eq,Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro a _
  simp [occurs,mul_add]

theorem old_size_bound {c n} (E : Construction c n) (law : PatternLaw E) (near : NearUnit E)
    (rank : 2≤R n) (δ : ℚ) (cap : envelope n E.H 2≤(δ:ℝ)) (err : 4*(δ:ℝ)≤(realWidth c n)^(-20:ℝ))
    (non : 0≤δ) :
    (n:ℝ)*(2-28*(n:ℝ)^(-(1/100000):ℝ))-(n:ℝ)*(realWidth c n)^(-20:ℝ) ≤
      (E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):ℝ) := by
  let B:=(squarePoints n).toFinset
  let d:=dir (.row)
  have hd : d∈dirs (R n):=dirs_special E.window.positiveR .row
  have each (p : GridPoint) (hp : p∈B) : (E.α+E.β-2*δ)/(n:ℚ)≤E.prob [p] []+E.prob [] [p]:=by
    have mem : p∈line n d p:=by
      apply List.mem_toFinset.mpr;apply List.mem_filter.mpr
      exact ⟨List.mem_toFinset.mp hp,by simp [parallel]⟩
    obtain ⟨a,b,_⟩:=physical_entries E law δ cap rank d p hd
    have f:=a ⟨p,mem⟩; have g:=b ⟨p,mem⟩
    rw [(table_cylinders E d p hd).1] at f
    rw [(table_cylinders E d p hd).2.1] at g
    obtain ⟨f',_⟩:=abs_le.mp f
    obtain ⟨g',_⟩:=abs_le.mp g
    change -(δ/n)≤E.prob [p] []-E.α/n at f'
    change -(δ/n)≤E.prob [] [p]-E.β/n at g'
    rw [sub_div,add_div,mul_div_assoc];linarith
  have old:=Finset.sum_le_sum each
  have size : B.card=n*n:=by
    change ((gridRowsFrom n 0 n).toFinset).card=_
    rw [List.toFinset_card_of_nodup (gridRows_nodup n 0 n),length_gridRowsFrom]
  have hn : (0:ℚ)<n:=by exact_mod_cast E.positive
  rw [Finset.sum_const,← old_size_identity E,nsmul_eq_mul,size,Nat.cast_mul] at old
  have val : (n:ℚ)*n*((E.α+E.β-2*δ)/n)=(n:ℚ)*(E.α+E.β-2*δ):=by field_simp
  rw [val] at old
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr old)
  push_cast
  rw [←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have z : (0:ℝ)≤δ:=by exact_mod_cast non
  linarith only [near.1.1,near.2.1,err,z]

end
end NoFourCircle.ThirdLayer.SquareReference
