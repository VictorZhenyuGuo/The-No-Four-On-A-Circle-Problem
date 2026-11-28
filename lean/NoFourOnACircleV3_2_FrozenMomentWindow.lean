import NoFourOnACircleV3_2_AxisMomentWindow
import NoFourOnACircleV3_2_FrozenSourceCost
/-! # Physical frozen-line second moment throughout the full growing window -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open BandwidthImplementation LocalProbeLoss
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenCut (absorb : Bool) (m : Model) (n : ℕ) (b : Direction) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) (p q : ThirdLayer.Site) :=
  let base:=frozenBase n b x F (selectedFree m n p b absorb) (selectedFree m n q b absorb)
  let J:=frozenSlots m b p q
  if absorb then orderPoly (grid n) m.heavy base J k else truncPoly (grid n) m.heavy base J k

theorem physical_line {ι : Type} (O : Finset ι) (mass : ι→ℚ) (hit : ι→Prop) (w : ι→ThirdLayer.Site→ℚ)
    (sites : List ThirdLayer.Site) (nd : sites.Nodup) (A : Finset ThirdLayer.Site) (table : sites.toFinset=A) (n : ℕ) :
    (∑j∈O,mass j*(if hit j then (FractionalClipping.total sites (w j)/(n:ℚ))^2 else 0))=
      (∑p∈A,∑q∈A,∑j∈O,mass j*(if hit j then w j p*w j q else 0))/(n:ℚ)^2 := by
  let t (j p q):=mass j*(if hit j then w j p*w j q else 0)
  have one (j) : mass j*(if hit j then (FractionalClipping.total sites (w j)/(n:ℚ))^2 else 0)=
      (∑p∈A,∑q∈A,t j p q)/(n:ℚ)^2 := by
    by_cases h: hit j
    · have eq : FractionalClipping.total sites (w j)=∑p∈A,w j p := by rw [FractionalClipping.total,←table,←List.sum_toFinset _ nd]
      simp only [h,ite_true,t,eq,div_pow]
      simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      ring
    · simp [h,t]
  rw [Finset.sum_congr rfl (fun j _=>one j),←Finset.sum_div]
  congr 1
  rw [Finset.sum_comm (s:=O) (t:=A)]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_comm

private theorem aggregate {ι : Type*} (A : Finset ι) (X Y Z : ι→ι→ℝ) (n : ℕ) (leN : A.card≤n) (e : ℝ) (nn : 0≤e)
    (each : ∀p∈A,∀q∈A,|X p q-Y p q|≤Z p q+e) :
    |(∑p∈A,∑q∈A,X p q)/(n:ℝ)^2-(∑p∈A,∑q∈A,Y p q)/(n:ℝ)^2|≤(∑p∈A,∑q∈A,Z p q)/(n:ℝ)^2+e := by
  let den:=(n:ℝ)^2
  have dx : 0≤den:=sq_nonneg _
  have absSum :
      |(∑p∈A,∑q∈A,X p q)-(∑p∈A,∑q∈A,Y p q)|≤∑p∈A,∑q∈A,(Z p q+e) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro p hp
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (each p hp))
  have id : (∑p∈A,∑q∈A,(Z p q+e))=(∑p∈A,∑q∈A,Z p q)+(A.card:ℝ)^2*e := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  have sz : (A.card:ℝ)^2≤den :=pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast leN) 2
  have cap : (A.card:ℝ)^2*e/den≤e := by
    by_cases d0 : den=0
    · simpa [d0] using nn
    · exact (div_le_iff₀ (lt_of_le_of_ne dx (Ne.symm d0))).mpr ((mul_le_mul_of_nonneg_right sz nn).trans_eq (mul_comm _ _))
  rw [←sub_div,abs_div,abs_of_nonneg dx]
  apply (div_le_div_of_nonneg_right absSum dx).trans
  rw [id,add_div]
  exact add_le_add le_rfl cap

theorem frozen_source_reduction {c n} (E : Construction c n) (law : PatternLaw E) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site)
    (hF : supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F) (k : ℕ) (rank : 68+3*k≤R n)
    (ε : ℝ) (rate : envelope n E.H (68+3*k)*(18*((k:ℝ)+1)*(orderFactor (model E) k:ℝ)^k*(10^9*(sourceCap E.H:ℝ))^16)≤ε) :
    let X:=asExperiment E
    let m:=model E
    let A:=(grid n).filter (fun y=>aligned b x y=true)
    let L:=PopulationTransfer.leading n E.α E.β E.H
    let M:=∑j∈X.atoms,X.law.mass j*(if actualRecord b x (X.first j) (X.second j)=F then
      (FractionalClipping.total (m.line b x) (m.actual (X.first j) (X.second j))/(n:ℚ))^2 else 0)
    |(M:ℝ)-(∑p∈A,∑q∈A,(predicted (frozenCut false m n b x F k p q) L:ℝ))/(n:ℝ)^2|≤
      (∑p∈A,∑q∈A,(predicted (frozenCut true m n b x F k p q) L:ℝ))/(n:ℝ)^2+ε/(n:ℝ)^recordSize F := by
  intro X m A L M
  let w j:=m.actual (X.first j) (X.second j)
  let h j:=actualRecord b x (X.first j) (X.second j)=F
  let y (p q : ThirdLayer.Site):=∑j∈X.atoms,X.law.mass j*(if h j then w j p*w j q else 0)
  let P (t p q):=frozenCut t m n b x F k p q
  have eqA : (m.line b x).toFinset=A := by ext z;simp [m,Model.line,model,A]
  have nd : (m.line b x).Nodup:=(grid n).nodup_toList.filter _
  have val : (M:ℝ)=(∑p∈A,∑q∈A,(y p q:ℝ))/(n:ℝ)^2 := by
    have v:=congrArg (fun r : ℚ=>(r:ℝ)) (physical_line X.atoms X.law.mass h w (m.line b x) nd A eqA n)
    change (M:ℝ)=(((_/(n:ℚ)^2:ℚ):ℝ)) at v
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sum] at v
    simp_rw [Rat.cast_sum] at v
    simpa only [M,y,Rat.cast_sum] using v
  let Q:=(k+1:ℝ)*(orderFactor m k:ℝ)^k*(10^9*(sourceCap E.H:ℝ))^16
  have op : 0≤(orderFactor m k:ℝ):=by unfold orderFactor;positivity
  have qp : 0≤Q:=by dsimp only [Q];positivity
  have H2 : (2:ℝ)<E.H:= by exact_mod_cast E.width
  have first : 0≤envelope n (E.H:ℝ) (66+3*k):=by unfold envelope;positivity
  have last : 0≤envelope n (E.H:ℝ) (68+3*k):=by unfold envelope;positivity
  have en:=envelope_mono n H2 (show 66+3*k≤68+3*k by omega)
  have pp : 0≤4*Q/(n:ℝ)^recordSize F:=by positivity
  have cap : envelope n (E.H:ℝ) (66+3*k)*(4*Q/(n:ℝ)^recordSize F)≤ε/(n:ℝ)^recordSize F := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (mul_le_mul en (by linarith only [qp] : 4*Q≤18*Q) (by linarith only [qp]) last).trans
    simpa only [Q,mul_assoc] using rate
  have pos : 0≤ε:=by
    apply le_trans _ rate
    positivity
  have lineSize : A.card≤n := row_length E x b hb
  rw [val]
  apply aggregate A _ _ _ n lineSize _ (div_nonneg pos (by positivity))
  intro p hp q hq
  have s:=frozen_leading E law m rfl x p q b hb F hF k (by omega)
  have cst:= (Rat.cast_le (K:=ℝ)).mpr (frozen_pair_source_cost E α β x p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 b hb F k)
  change ((|(y p q)-predicted (P false p q) L|:ℚ):ℝ)≤(predicted (P true p q) L:ℝ)+
     envelope n E.H (66+3*k)*((cost (P false p q) n:ℝ)+(cost (P true p q) n:ℝ)) at s
  simp only [Rat.cast_abs,Rat.cast_sub] at s
  apply s.trans
  apply add_le_add le_rfl
  apply le_trans _ cap
  apply mul_le_mul_of_nonneg_left _ first
  change (((cost (P false p q) n+cost (P true p q) n:ℚ):ℝ))≤_ at cst
  push_cast at cst
  simpa only [Q,mul_assoc] using cst
/-- At the original diverging order the entire two-root probability-substitution
loss for the frozen line is at most H_real⁻²⁰ on the scale n⁻ˢ⁽ᶠ⁾. -/
theorem paper_frozen_cutoff : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,PatternLaw E ∧ ∀(b : Direction),b∈(model E).dirs →
      ∀(x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site),
    supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F →
    let X:=asExperiment E
    let m:=model E
    let A:=(grid n).filter (fun y=>aligned b x y=true)
    let L:=PopulationTransfer.leading n E.α E.β E.H
    let k:=truncationOrder n
    let M:=∑j∈X.atoms,X.law.mass j*(if actualRecord b x (X.first j) (X.second j)=F then
      (FractionalClipping.total (m.line b x) (m.actual (X.first j) (X.second j))/(n:ℚ))^2 else 0)
    |(M:ℝ)-(∑p∈A,∑q∈A,(predicted (frozenCut false m n b x F k p q) L:ℝ))/(n:ℝ)^2|≤
      (∑p∈A,∑q∈A,(predicted (frozenCut true m n b x F k p q) L:ℝ))/(n:ℝ)^2+(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F := by
  obtain ⟨c,cp,rates⟩:=source_window
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rates,paper_marked_parameters cp,lg.eventually_ge_atTop 10000000] with n bounds data big
  obtain ⟨E,law,_,α,β,_⟩:=data
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  let D:=sourceCap E.H
  have dh : (D:ℝ)≤(E.H:ℝ)^520 := by exact_mod_cast sourceCap_bound (H:=E.H) (by exact_mod_cast hh)
  have dpos : 0≤(D:ℝ) := by exact_mod_cast (by unfold D sourceCap;positivity [E.width] : (0:ℚ)≤D)
  exact ⟨E,law,fun b hb x F hF=>frozen_source_reduction E law α β b hb x F hF _ bounds.1 _ (bounds.2 E D dpos dh)⟩

end
end NoFourCircle.ThirdLayer.SquareReference
