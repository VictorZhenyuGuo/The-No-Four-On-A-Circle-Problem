import NoFourOnACircleV3_3_HostThirdUnionSize
import NoFourOnACircleV3_3_HostThirdAbort
import NoFourOnACircleV3_3_HostThirdResourceExcess
import NoFourOnACircleV3_2_ThirdUnionMean

/-! # Expected size of the actual finite three-layer host population -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid ThirdGraph TwoColourPopulation FractionalClipping Filter
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

theorem union_mean : ∀ᶠ n : ℕ in atTop,∀{c : ℝ} (host : Finset GridPoint) (E : HostPopulation.Construction c n host) (w : LoadWindow (HostTransfer.modelData E))
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
    let h:=physical E w ds
    let clipped:=∑j∈HostTransfer.atoms E,E.population.mass j*total (h j).base (h j).newWeight
    let old:=E.population.average (fun l=>((l.1.toFinset∪l.2.toFinset).card:ℚ))
    old+ThirdGraph.factor n E.σ*clipped/n-n*weightBound E.H*(1/n+rejectionCost n E.H)≤
      (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  filter_upwards [History.thinning_failure,SecondGraph.exp_le_reciprocal,codegree_abort] with n thinner tail abort
  intro c host E w ds h clipped old
  let bad (j:E.population.Ω):=¬(h j).G.CodegreeCap (SecondGraph.codeLimit n)
  let deg (j:E.population.Ω):=(h j).layer E.window E.positive
  let N:ℚ:=n;let U:=weightBound E.H;let a:=ThirdGraph.factor n E.σ
  have np : 0<N:=by dsimp only [N];exact_mod_cast (show 0<n from E.positive)
  have up : 0<U :=by dsimp [U,weightBound];positivity [E.width]
  have nn (j:E.population.Ω) : 0≤E.population.mass j:=E.population.nonneg j
  have mass : (∑j∈HostTransfer.atoms E,E.population.mass j)=1:=by
    have z:=atom_mass E
    simpa only [total,←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] using z
  have est (j) : a/N*total (h j).base (h j).newWeight-N*U*(1/N+(if bad j then 1 else 0))
      ≤(deg j).average (fun ys=>(ys.length:ℚ)):=by
    have fp : (h j).failure≤1/N := by
      apply (Rat.cast_le (K:=ℝ)).mp
      simpa only [N,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (thinner E.window (h j) E.slack.1).trans tail
    have z:=cost_per_history E.window E.positive (h j) (1/N) fp (by positivity)
    change a*_/N-N*U*(1/N+(if (h j).G.CodegreeCap (SecondGraph.codeLimit n) then 0 else 1))≤_ at z
    simpa only [bad,ite_not,div_mul_eq_mul_div] using z
  have code : (∑j∈HostTransfer.atoms E,E.population.mass j*(if bad j then 1 else 0))≤rejectionCost n E.H:=by
    convert abort host E w using 1
    apply Finset.sum_congr rfl;intro j _
    change E.population.mass j*(if bad j then 1 else 0)=(if bad j then E.population.mass j else 0)
    split <;> simp
  have bound:=Finset.sum_le_sum (s:=HostTransfer.atoms E) (fun j _=>mul_le_mul_of_nonneg_left (est j) (nn j))
  have eqj (j:E.population.Ω) :
      E.population.mass j*(a/N*total (h j).base (h j).newWeight-N*U*(1/N+(if bad j then 1 else 0)))=
      a/N*(E.population.mass j*total (h j).base (h j).newWeight)-N*U*(E.population.mass j*(1/N)+E.population.mass j*(if bad j then 1 else 0)):=by ring
  simp_rw [eqj] at bound
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,mass,one_mul] at bound
  rw [actual_union_size]
  change old+_*clipped/N-_*(_+_)≤old+_
  have price:=mul_le_mul_of_nonneg_left (add_le_add_left code (1/N)) (mul_nonneg np.le up.le)
  change a/N*clipped-N*U*(1/N+_)≤_ at bound
  rw [div_mul_eq_mul_div] at bound
  linarith only [bound,price]

end
end NoFourCircle.HostThird
