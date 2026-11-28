import NoFourOnACircleV3_3_HostFrozenLaw
import NoFourOnACircleV3_3_HostPhysicalSupport

/-! # Expected size of the actual two-layer host union -/
namespace NoFourCircle.HostTransfer
open HostPopulation TwoColourPopulation FirstSource FirstDirections PaperScale
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

theorem old_size_identity {c n host} (E : HostPopulation.Construction c n host) :
    E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))=
      ∑p∈host,(E.prob [p] []+E.prob [] [p]) := by
  let B:=host
  have eq (i : E.population.Ω) : let S:=E.population.outcome i
      ((S.1.toFinset∪S.2.toFinset).card:ℚ)=
        ∑p∈B, ((if p∈S.1 then 1 else 0)+(if p∈S.2 then 1 else 0):ℚ) := by
    intro S
    have supp := support E i
    have ok : PaperCompatible n (R n) S.1.toFinset S.2.toFinset := supp.1
    have amount (A : List GridPoint) (h : A.toFinset⊆B) :
        (∑p∈B,(if p∈A then 1 else 0:ℚ))=A.toFinset.card:=by
      have eqB : B.filter (fun p=>p∈A)=A.toFinset:=by
        ext p;simp only [Finset.mem_filter,List.mem_toFinset]
        exact ⟨And.right,fun ha=>⟨h (List.mem_toFinset.mpr ha),ha⟩⟩
      rw [←Finset.sum_filter,eqB];simp
    rw [Finset.card_union_of_disjoint ok.1,Finset.sum_add_distrib,amount _ (fun p hp => supp.2.2.2.1 p (List.mem_toFinset.mp hp)),
      amount _ (fun p hp => supp.2.2.2.2 p (List.mem_toFinset.mp hp)),Nat.cast_add]
  unfold Population.average HostPopulation.Construction.prob
  simp only [Population.average]
  simp_rw [eq,Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro a _
  simp [occurs,mul_add]

theorem old_size_bound {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (inside : ∀ p ∈ host, p ∈ squarePoints n)
    (rank : 2 ≤ R n) (δ : ℚ) (cap : envelope n E.H 2 ≤ (δ:ℝ)) :
    (host.card:ℚ) * (E.α + E.β - 2*δ) / n ≤
      E.population.average (fun S => ((S.1.toFinset ∪ S.2.toFinset).card:ℚ)) := by
  let d := dir (.row)
  have hd : d ∈ dirs (R n) := dirs_special E.window.positiveR .row
  have each (p : GridPoint) (hp : p ∈ host) :
      (E.α+E.β-2*δ)/(n:ℚ) ≤ E.prob [p] [] + E.prob [] [p] := by
    have mem : p ∈ HostFrozenLine.line n host d p := by
      apply List.mem_toFinset.mpr
      exact (HostKernel.mem_line n host d p p).mpr ⟨inside p hp,by simp [parallel],hp⟩
    obtain ⟨a,b,_⟩ := HostFrozenLine.physical_entries E law δ cap rank d p hd
    have f := a ⟨p,mem⟩
    have g := b ⟨p,mem⟩
    rw [(HostFrozenLine.table_cylinders E d p hd).1] at f
    rw [(HostFrozenLine.table_cylinders E d p hd).2.1] at g
    obtain ⟨f',_⟩ := abs_le.mp f
    obtain ⟨g',_⟩ := abs_le.mp g
    change -(δ/n) ≤ E.prob [p] [] - E.α/n at f'
    change -(δ/n) ≤ E.prob [] [p] - E.β/n at g'
    rw [sub_div,add_div,mul_div_assoc]
    linarith
  have bound := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,←old_size_identity E] at bound
  exact (by simpa only [mul_div_assoc] using bound)

end
end NoFourCircle.HostTransfer
