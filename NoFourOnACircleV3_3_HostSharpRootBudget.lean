import NoFourOnACircleV3_3_HostRowIntegral
import NoFourOnACircleV3_3_HostSpecialRows

/-! # Uniform normalized budget for every choice of ordinary old and new roots -/
namespace NoFourCircle.ThirdLayer.HostThirdSpread
open ThirdSpread HostMergedRootLines BandwidthImplementation TwoColourPopulation PaperScale SquareReference TwoAxisRoots PopulationTransfer FixedOrder AxisVacancy JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable

def rowBudget : ℚ:=2^5*3^16+1

theorem row_budget {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E)
    (rank : 20≤R n) (loss : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (A P : Finset Site) (box : A∪P⊆grid n) (dis : Disjoint A P) (size : (A∪P).card≤4) (safe : nonSpecial (A∪P)) :
    (n:ℚ)^A.card*∑j∈(HostTransfer.atoms E),E.population.mass j*event (HostTransfer.oldUnion E j) A*((rootRows E P).map (fun r=>r.value (HostTransfer.oldUnion E j))).prod≤rowBudget:=by
  let prob:=JointPattern.marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E)
  let C:=E.H^6
  have h100 : (100:ℚ)≤E.H:=by exact_mod_cast w.width
  have h1 : 1≤E.H:=by linarith only [h100]
  have h0:=zero_le_one.trans h1
  have hn : 0<(n:ℚ):=by exact_mod_cast E.positive
  have c1 : 100*E.H+4≤C:=by
    have a:=mul_le_mul_of_nonneg_right h100 h0
    have t:=mul_le_mul_of_nonneg_right h100 (pow_nonneg h0 2)
    have t' : E.H^2≤E.H^3:=pow_le_pow_right₀ h1 (by decide)
    have cap : E.H^3≤C:=pow_le_pow_right₀ h1 (by decide : 3≤6)
    nlinarith only [h100,a,t,t',cap,sq_nonneg (E.H-100)]
  have c4 : 4≤C:=by linarith only [c1,h0]
  have cw : 2*SecondGraph.W E.H≤C:=by
    have one : 1+E.H≤2*E.H:=by linarith only [h1]
    have power:=pow_le_pow_left₀ (by linarith only [h1] : 0≤1+E.H) one 4
    have factor : (32:ℚ)≤E.H^2:=(by linarith only [h100] : (32:ℚ)≤E.H).trans (by simpa using (pow_le_pow_right₀ h1 (by decide : 1≤2)))
    have mult:=mul_le_mul_of_nonneg_left factor (pow_nonneg h0 4)
    unfold SecondGraph.W;dsimp only [C];rw [show (6:ℕ)=4+2 by decide,pow_add];nlinarith only [power,mult]
  have base:=finite_old_bases E law w rank C c4 cw
  have cc:=(Finset.card_union_of_disjoint dis)
  have len : (rootRows E P).length=P.card*4:=by
    simp only [rootRows,List.length_map,Finset.length_toList,rowKeys,Finset.card_product]
    rfl
  have psafe : nonSpecial P:=fun x hx y hy=>safe x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  rw [←norm_integral E hn]
  have result:=marked_regular n hn E.H C c1 h0 prob base.1 base.2 A (rootRows E P) (by rw [len];omega)
    (square_rows_bounded E P (Finset.subset_union_right.trans box)) (square_sparse E P psafe)
    (square_rows_clear E A P (Finset.subset_union_left.trans box) dis safe)
  have lg : (1:ℝ)≤realWidth c n:=by linarith only [w.width,E.bandwidth.2]
  have gain : 10*E.H^2600/(n:ℚ)≤1:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one]
      using loss.trans (Real.rpow_le_one_of_one_le_of_nonpos lg (by norm_num))
  have err : C^(A.card+3*(rootRows E P).length+2)/(n:ℚ)≤1:=by
    have p:=pow_le_pow_right₀ h1 (show 6*(A.card+3*(rootRows E P).length+2)≤2600 by rw [len];omega)
    dsimp only [C];rw [←pow_mul]
    exact (div_le_div_of_nonneg_right (p.trans (by linarith only [pow_nonneg h0 2600])) hn.le).trans gain
  have lead1:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show A.card+1≤5 by omega)
  have lead2:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) (show (rootRows E P).length≤16 by rw [len];omega)
  exact result.trans (add_le_add (mul_le_mul lead1 lead2 (by positivity) (by norm_num)) err)

end
end NoFourCircle.ThirdLayer.HostThirdSpread
