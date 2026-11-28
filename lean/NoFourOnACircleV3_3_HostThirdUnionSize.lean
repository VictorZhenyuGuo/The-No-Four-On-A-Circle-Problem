import NoFourOnACircleV3_3_HostThirdSupport
import NoFourOnACircleV3_2_ThirdUnionSize

/-! # Exact first moments of the actual three-layer host union -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid ThirdGraph TwoColourPopulation
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 700000

theorem atom_sum {c n host} (E : HostPopulation.Construction c n host) (f : E.population.Ω→ℚ) :
    (∑o∈HostTransfer.atoms E,E.population.mass o*f o)=∑o,E.population.mass o*f o := by
  rw [HostTransfer.atoms,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h:0<E.population.mass o
  · simp [h]
  · have z:E.population.mass o=0:=(not_lt.mp h).antisymm (E.population.nonneg o)
    simp [z]

theorem actual_union_size {c n host} (E : HostPopulation.Construction c n host) (window : LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    (unionLaw E (actualLast E window degrees)).average (fun Z=>(Z.card:ℚ))=
      E.population.average (fun l=>((l.1.toFinset∪l.2.toFinset).card:ℚ))+
      ∑j∈HostTransfer.atoms E,E.population.mass j*((physical E window degrees j).layer E.window E.positive).average (fun ys=>(ys.length:ℚ)) := by
  let P:=fun j=>(physical E window degrees j).layer E.window E.positive
  let old:=fun j=>(HostTransfer.oldUnion E j).card
  have cards (j : E.population.Ω) (i : (P j).Ω) :
     (HostTransfer.oldUnion E j∪(((P j).outcome i).map coordinates).toFinset).card=old j+((P j).outcome i).length:=by
    have h:=(physical E window degrees j).supported E.window E.positive i
    have dis : Disjoint (HostTransfer.oldUnion E j) (((P j).outcome i).map coordinates).toFinset:=by
      apply Finset.disjoint_left.mpr;intro x hx hy
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
      have z:=(graph_base_support (HostTransfer.modelData E) (HostTransfer.first E j) (HostTransfer.second E j) p (h.2 p hp)).1
      exact z (by simpa [HostTransfer.oldUnion] using hx)
    rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (h.1.1.map (coordinates_injective n)),List.length_map]
  have oldCard (j : E.population.Ω) : old j=((E.population.outcome j).1.toFinset∪(E.population.outcome j).2.toFinset).card:=by
    let a:=(E.population.outcome j).1;let b:=(E.population.outcome j).2
    have eq : HostTransfer.oldUnion E j=(a.toFinset∪b.toFinset).image loc:=by
      change (a.map loc).toFinset∪(b.map loc).toFinset=_
      ext z;simp [Finset.image_union]
    have inj:Function.Injective loc:=fun x y e=>by cases x;cases y;cases e;rfl
    exact (congrArg Finset.card eq).trans (Finset.card_image_of_injective _ inj)
  have sumpos := atom_sum E (fun j=>(P j).average (fun ys=>(ys.length:ℚ)))
  change (∑j∈HostTransfer.atoms E,E.population.mass j*(P j).average (fun ys=>(ys.length:ℚ)))=_ at sumpos
  rw [sumpos]
  change (∑ij : Σj : E.population.Ω,(P j).Ω,E.population.mass ij.1*(P ij.1).mass ij.2*
     ((HostTransfer.oldUnion E ij.1∪(((P ij.1).outcome ij.2).map coordinates).toFinset).card:ℕ))=_
  rw [Fintype.sum_sigma]
  unfold Population.average
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  simp_rw [cards,Nat.cast_add,mul_assoc,mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Population.total,one_mul,oldCard]

end
end NoFourCircle.HostThird
