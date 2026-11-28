import NoFourOnACircleV3_2_WeightedPairIdentity
/-! # Absolute coefficient scale of the two compulsory reflected partners -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open FixedOrder TwoAxisRoots AxisVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem old_cost (n : ℕ) (u : ThirdLayer.Site) :
    cost (oldPoly u) n=2/(n:ℚ)+1/(n:ℚ)^2 := by
  simp [cost,oldPoly,mon,charge]
  ring

/-- Even on the repeated-partner diagonal each term requires at least
one labelled site. Away from it the two normalizations multiply exactly. -/
theorem old_pair_cost (n : ℕ) (u v : ThirdLayer.Site) :
    cost (times (oldPoly u) (oldPoly v)) n=
      if u=v then 2/(n:ℚ)+7/(n:ℚ)^2 else (2/(n:ℚ)+1/(n:ℚ)^2)^2 := by
  by_cases eq : u=v
  · subst v
    simp [cost,times,oldPoly,mon,mulMon,charge]
    ring
  · simp [cost,times,oldPoly,mon,mulMon,charge,eq,Ne.symm eq]
    ring

theorem old_pair_sum (n : ℕ) (hb : ThirdLayer.Site→ThirdLayer.Site→Bool) (a : Axis) :
    let A:=reflectedPairs (grid n) hb a
    let rep:=2/(n:ℚ)+7/(n:ℚ)^2
    let distinct:=(2/(n:ℚ)+1/(n:ℚ)^2)^2
    (∑e∈A,∑f∈A,cost (times (oldPoly e.2) (oldPoly f.2)) n)=
      (A.card:ℚ)*rep+(A.card:ℚ)*(A.card-1:ℕ)*distinct := by
  intro A rep distinct
  have each (e) (he : e∈A) :
      (∑f∈A,cost (times (oldPoly e.2) (oldPoly f.2)) n)=rep+(A.card-1:ℕ)*distinct := by
    rw [←Finset.sum_erase_add _ _ he,old_pair_cost,if_pos rfl]
    have off (f) (hf : f∈A.erase e) :
        cost (times (oldPoly e.2) (oldPoly f.2)) n=distinct := by
      have ne : e.2≠f.2 := fun h=>(Finset.mem_erase.mp hf).1 (endpoint_injective true he (Finset.mem_erase.mp hf).2 h).symm
      rw [old_pair_cost,if_neg ne]
    rw [Finset.sum_congr rfl off,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem he,add_comm]
  rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul]
  ring

end
end NoFourCircle.ThirdLayer.PopulationTransfer
