import NoFourOnACircleV3_2_ThirdUnionSpread
import NoFourOnACircleV3_2_PairKernel

/-! # Sharp old-layer estimates without unprescribed special incidences -/
namespace NoFourCircle.ThirdLayer.ThirdSpread
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation JointPattern JointPattern.History
open RootTestGeometry PaperPattern RegularDensity AxisAssignments.AllLine JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

def nonSpecial (X : Finset Site) := ∀p∈X,∀u∈X,p≠u→∀e : Dir,¬parallel (dir e) (point p) (point u)

theorem no_kernel_cost (n : ℕ) (H : ℚ) (I Q : List GridPoint) (off : avoids n I Q) :
    kernels n H I Q=1:=by
  rw [product_over_lines,frameKernel];apply List.prod_eq_one
  intro x hx
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hx
  obtain ⟨q,hq,hl⟩:=List.mem_flatMap.mp hl
  obtain ⟨e,_,rfl⟩:=List.mem_map.mp hl
  have absent : ¬((Line.mk q e).carrier n∩I.toFinset).Nonempty:=by
    rintro ⟨u,hu⟩;obtain ⟨on,old⟩:=Finset.mem_inter.mp hu
    exact off q hq u (List.mem_toFinset.mp old) e on
  simp [factor,select,absent]

theorem small_envelope {c n} (E : Construction c n) (w : MomentPaperWindow E) :
    envelope n E.H 20≤1:=by
  let k:=truncationOrder n;let G:=realWidth c n
  have H100:=w.width
  have GH:=E.bandwidth.2
  have G100 : 100≤G:=H100.trans GH
  have kb : 0≤(k:ℝ):=Nat.cast_nonneg _
  let M:=(G+2)*((k:ℝ)+2)
  have M1 : 1≤M:=by dsimp [M];nlinarith only [G100,kb,mul_nonneg (by linarith only [G100] : 0≤G) kb]
  have gm : G+2≤M:=le_mul_of_one_le_right (by linarith only [G100]) (by linarith only [kb])
  have inlog : ((E.H:ℝ)+2)*22≤M^2:=by rw [sq];exact mul_le_mul (by linarith only [GH,gm]) (by linarith only [G100,gm]) (by norm_num) (by linarith only [M1])
  have lg:=Real.log_le_log (show (0:ℝ)<((E.H:ℝ)+2)*22 by linarith only [H100]) inlog
  rw [Real.log_pow] at lg
  have L0:=Real.log_nonneg M1
  have cf : 1386*2≤20000*((k:ℝ)+1):=by linarith only [kb]
  have sub : envelope n E.H 20≤singleSourceBound c n k:=by
    unfold envelope singleSourceBound
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    change 66*((20:ℝ)+1)*Real.log (((E.H:ℝ)+2)*(20+2))≤20000*((k:ℝ)+1)*Real.log M
    norm_num only [show (20:ℝ)+1=21 by norm_num,show (20:ℝ)+2=22 by norm_num,show (66:ℝ)*21=1386 by norm_num]
    calc
      _≤1386*(2*Real.log M):=mul_le_mul_of_nonneg_left lg (by norm_num)
      _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cf L0
  have ref : 0≤refTailBound c n k:=by unfold refTailBound;positivity [show 0<G by linarith only [G100]]
  apply sub.trans ((le_add_of_nonneg_right ref).trans (w.reserve.trans ?_))
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [G100] : 1≤G) (by norm_num)

theorem coloured_regular {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 20≤R n) (I Q : Finset Site) (len : I.card+Q.card≤20)
    (off : avoids n (I.toList.map point) (Q.toList.map point)) :
    let X:=asExperiment E
    SharedProbe.prob X.atoms X.law.mass X.first X.second I Q≤2/(n:ℚ)^(I.card+Q.card):=by
  intro X
  let h:=I.card+Q.card
  let v:=SharedProbe.prob X.atoms X.law.mass X.first X.second I Q
  let d:=leading n E.α E.β E.H I Q
  have hn : 0<(n:ℚ):=by exact_mod_cast (show 0<n from E.positive)
  have bound : d≤1/(n:ℚ)^h:=by
    unfold d leading
    split
    · rw [no_kernel_cost n E.H _ _ off,mul_one]
      dsimp only [h]
      rw [div_pow,div_pow,div_mul_div_comm,←pow_add]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul (pow_le_one₀ w.first.1 w.first.2) (pow_le_one₀ w.second.1 w.second.2) (pow_nonneg w.second.1 _) zero_le_one).trans_eq (one_mul _)
    · positivity
  have er:=physical_leading E law I Q len rank
  have es:=er.trans (div_le_div_of_nonneg_right (small_envelope E w) (pow_nonneg (Nat.cast_nonneg n) _))
  have qa : |v-d|≤1/(n:ℚ)^h:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,v,d,X,h] using es
  have up:=(le_abs_self (v-d)).trans qa
  change v≤2/(n:ℚ)^h
  calc
    _≤1/(n:ℚ)^h+1/(n:ℚ)^h:=by linarith only [up,bound]
    _=_:=by ring

theorem old_by_labels {n} (E : Experiment n) (X : Finset Site) :
    marginal E.atoms E.law.mass (oldUnion E) X≤
    ∑I∈X.powerset,SharedProbe.prob E.atoms E.law.mass E.first E.second I (X\I):=by
  let trial := fun (o : E.law.Ω) (I : Finset Site)=>(∀x∈I,x∈E.first o) ∧ ∀x∈X\I,x∈E.second o
  have trim (o : E.law.Ω) (_ : o∈E.atoms) : E.law.mass o*event (oldUnion E o) X ≤
      ∑I∈X.powerset,if trial o I then E.law.mass o else 0 := by
    have h0 (I) : 0≤(if trial o I then E.law.mass o else 0) := by split <;> first | exact E.law.nonneg _ | rfl
    by_cases yes : X⊆oldUnion E o
    · let I:=X.filter (fun x=>x∈E.first o)
      have one : I∈X.powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have good : trial o I:=by
        refine ⟨fun _ hi=>(Finset.mem_filter.mp hi).2,?_⟩
        intro x hx
        obtain ⟨used,no⟩:=Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (yes used) with old|new
        · exact (no (Finset.mem_filter.mpr ⟨used,List.mem_toFinset.mp old⟩)).elim
        · exact List.mem_toFinset.mp new
      have lb:=Finset.single_le_sum (s:=X.powerset) (f:=fun J=>if trial o J then E.law.mass o else 0) (fun J _=>h0 J) one
      simpa only [event,if_pos yes,if_pos good,mul_one] using lb
    · simpa only [event,if_neg yes,mul_zero] using Finset.sum_nonneg (s:=X.powerset) (fun I _=>h0 I)
  unfold marginal
  apply (Finset.sum_le_sum trim).trans
  rw [Finset.sum_comm]
  have value (I) : (∑i∈E.atoms,if trial i I then E.law.mass i else 0)=SharedProbe.prob E.atoms E.law.mass E.first E.second I (X\I) := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : trial o I
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  simp_rw [value]
  exact le_refl _

theorem old_regular {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 20≤R n) (Z : Finset Site) (len : Z.card≤20) (safe : nonSpecial Z) :
    let X:=asExperiment E
    marginal X.atoms X.law.mass (oldUnion X) Z≤2*(2/(n:ℚ))^Z.card:=by
  intro X
  have each (I) (mem : I∈Z.powerset) : SharedProbe.prob X.atoms X.law.mass X.first X.second I (Z\I)≤2/(n:ℚ)^Z.card:=by
    have inc:=Finset.mem_powerset.mp mem
    have ar : I.card+(Z\I).card=Z.card:=by rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card inc]
    have off : avoids n (I.toList.map point) ((Z\I).toList.map point):=by
      intro q hq u hu e he
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hq
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hu
      have yy:=Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)
      have xx:=Finset.mem_toList.mp hx
      exact safe y yy.1 x (inc xx) (fun eq=>yy.2 (eq ▸xx)) e (mem_carrier.mp he).2
    simpa only [ar] using coloured_regular E law w rank I (Z\I) (ar ▸ len) off
  apply (old_by_labels X Z).trans ((Finset.sum_le_sum each).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul,div_pow]
  ring

end
end NoFourCircle.ThirdLayer.ThirdSpread
