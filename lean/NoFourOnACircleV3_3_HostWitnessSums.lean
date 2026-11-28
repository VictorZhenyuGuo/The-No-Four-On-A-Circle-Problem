import NoFourOnACircleV3_3_HostCrossingRecords
namespace NoFourCircle.HostFrozenLine
open RootTestVariance RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

theorem full_witness_sum {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (U : Finset (∀k,Entry (r k))) (W : Finset (Finset ThirdLayer.Site)) {m : ℕ}
    (nz : ∀u∈U,coefficient r u≠0) (sites : ∀u∈U,∃w∈W,w⊆needed r u)
    (ord : ∀w∈W,((desired r)∪w).card=(desired r).card+m)
    (a0 : 0≤E.α) (a1 : E.α≤1) (cap : (desired r).card+m≤(B n)^10001) :
    ∑u∈U,|coefficient r u*trueEntry E r u| ≤ (4:ℚ)^Fintype.card ι*(W.card:ℚ)*
      (4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+m)) := by
  let rate:=4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+m)
  have positive u : 0≤trueEntry E r u:=Finset.sum_nonneg (fun o _=>mul_nonneg (E.population.nonneg o) (mul_nonneg (by unfold occurs;split <;> norm_num) (by unfold occurs;split <;> norm_num)))
  have branch (s : ι→Bool×Bool) : (∑u∈U.filter (fun u=>stamp r u=s),|coefficient r u*trueEntry E r u|) ≤ W.card*rate := by
    let V:=U.filter (fun u=>stamp r u=s)
    have p:=physical_record_witness E r hd V s (fun u hu=>(Finset.mem_filter.mp hu).2) (desired r)
      (fun u hu=>all_pinned r u (nz u (Finset.mem_filter.mp hu).1)) W (fun u hu=>sites u (Finset.mem_filter.mp hu).1)
      (fun u=>|coefficient r u|) 1 zero_le_one (fun u _=>by simpa using coefficient_bound r u) a0 a1 (fun w hw=>(ord w hw).le.trans cap)
    have nn : 0≤∑u∈V,|coefficient r u| * trueEntry E r u:=Finset.sum_nonneg (fun u _=>mul_nonneg (abs_nonneg _) (positive u))
    rw [abs_of_nonneg nn,one_mul] at p
    simp_rw [abs_mul,fun u=>abs_of_nonneg (positive u)]
    apply p.trans_eq
    calc _ = ∑_w∈W,rate := Finset.sum_congr rfl (fun w hw=>by rw [ord w hw])
         _ = _ := by simp
  have e:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.univ) (g:=stamp r) (fun _ _=>Finset.mem_univ _) (fun u=>|coefficient r u*trueEntry E r u|)
  rw [←e];exact (Finset.sum_le_sum (fun s _=>branch s)).trans_eq (by simp [Fintype.card_prod,rate,mul_assoc])


end
end NoFourCircle.HostFrozenLine
