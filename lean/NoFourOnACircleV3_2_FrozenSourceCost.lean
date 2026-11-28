import NoFourOnACircleV3_2_SquareCosts
import NoFourOnACircleV3_2_FrozenCutoff
/-! # Frozen-line source budget at the manuscript's record-dependent normalization -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

def selectedFree (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) (f : Bool) :=
  if f then freeAbs m n p b else freeKept m n p b

theorem free_mul (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) (f : Bool) (Q : Poly) :
    times (selectedFree m n p b f) Q = chains (leftFactors m n (p,p) b f) Q := by
  let a:=mon ∅ ∅ (altered f ((2*m.G p)⁻¹))
  let g:=recordPoly {p} .empty
  let L:=rowFactors m n p b f
  let unit:=mon ∅ ∅ (1:ℚ)
  have eq : selectedFree m n p b f=times a (times g (chains L unit)) := by
    cases f <;> simp [selectedFree,freeAbs,freeKept,a,g,L,unit,rowFactors,altered,chains,absLines,lineProduct,List.foldr_map]
  rw [eq,times_assoc,times_assoc,chain_tail]
  simp only [leftFactors,chains,List.foldr_cons,List.foldr_append,List.foldr_nil]
  rfl

private theorem frozen_factors (m : Model) (n : ℕ) (x p q : ThirdLayer.Site) (b : Direction) (F : LineRecords.Record ThirdLayer.Site) (f : Bool) :
    readEq (frozenBase n b x F (selectedFree m n p b f) (selectedFree m n q b f))
    (chains (leftFactors m n (p,p) b f++leftFactors m n (q,q) b f) (recordPoly ((grid n).filter (fun v=>aligned b x v=true)) F)) := by
  let W:=recordPoly ((grid n).filter (fun v=>aligned b x v=true)) F
  let P:=selectedFree m n p b f
  let Q:=selectedFree m n q b f
  apply read_trans (read_comm W (times P Q))
  rw [times_assoc]
  dsimp only [P,Q]
  rw [free_mul,free_mul]
  simp only [chains,List.foldr_append]
  exact fun _=>rfl

theorem row_length {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (hb : b∈(model E).dirs) :
    ((grid n).filter (fun y=>aligned b p y=true)).card≤n := by
  have nz : b≠(0,0) := by
    have fw:=(Finset.mem_filter.mp (Finset.mem_toList.mp (show b∈inventory (R n) from hb))).2.1
    rintro rfl;simp [FirstDirections.forward] at fw
  exact line_card n b nz p

theorem frozen_base_cost {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (x p q : ThirdLayer.Site) (hp : p∈grid n) (hq : q∈grid n) (b : Direction) (hb : b∈(model E).dirs)
    (F : LineRecords.Record ThirdLayer.Site) (f : Bool) :
    let m:=model E
    cost (frozenBase n b x F (selectedFree m n p b f) (selectedFree m n q b f)) n≤
      (10^9*sourceCap E.H)^16 * (4/(n:ℚ)^recordSize F) := by
  intro m
  let P:=(p,p)
  let Q:=(q,q)
  let L:=leftFactors m n P b f++leftFactors m n Q b f
  let W:=recordPoly ((grid n).filter (fun y=>aligned b x y=true)) F
  let D:=sourceCap E.H
  have hd : (2:ℚ)^512≤D := by dsimp [D,sourceCap];linarith only [E.width]
  have d1 : 1≤D:=(one_le_pow₀ (by norm_num : (1:ℚ)≤2)).trans hd
  have resp : 9*E.H≤D := le_add_of_nonneg_left (by positivity)
  have c1 : 1≤10^9*D:=by linarith only [d1]
  have cap : L.length≤16 := by
    simp only [L,List.length_append]
    have ep:=factors_length m rfl P b f
    have eq:=factors_length m rfl Q b f
    omega
  have deg (T) (ht : T∈L) := (List.mem_append.mp ht).elim (factors_degree m P b f T) (factors_degree m Q b f T)
  have e (r : ThirdLayer.Site) (hr : r∈grid n) (T) (mem : T∈leftFactors m n (r,r) b f) (V : Poly) (sv : bounded V 100) :
      cost (times T V) n≤10^9*D*cost V n :=
    one_factor_budget E.positive m (r,r) b f D d1 ((square_denominator E α β r hr).trans hd)
      (fun d _ s=>((square_response E α β d r s).2).trans resp) (row_length E r) T mem V sv
  have step (T) (h : T∈L) (V : Poly) (sv : bounded V 100) : cost (times T V) n≤10^9*D*cost V n :=
    (List.mem_append.mp h).elim (fun ht=>e _ hp _ ht _ sv) (fun ht=>e _ hq _ ht _ sv)
  have bnd:=chain_budget n L W 2 6 100 (record_degree _ F) deg (by omega) _ (zero_le_one.trans c1) step
  rw [read_cost (frozen_factors m n x p q b F f) n]
  exact bnd.trans (mul_le_mul (pow_le_pow_right₀ c1 cap)
    (record_cost_bound _ n E.positive (row_length E x b hb) F) (budget_nonneg _ n) (pow_nonneg (zero_le_one.trans c1) _))

/-- The finite Section 3 replacement error for a frozen complete record costs
the factor n⁻ˢ where s is the number of present labels, including when
the two roots coincide or the record contains a missing label. -/
theorem frozen_pair_source_cost {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (x p q : ThirdLayer.Site) (hp : p∈grid n) (hq : q∈grid n) (b : Direction) (hb : b∈(model E).dirs)
    (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) :
    let m:=model E
    let J:=frozenSlots m b p q
    let P:=truncPoly (grid n) m.heavy (frozenBase n b x F (freeKept m n p b) (freeKept m n q b)) J k
    let A:=orderPoly (grid n) m.heavy (frozenBase n b x F (freeAbs m n p b) (freeAbs m n q b)) J k
    cost P n+cost A n≤4*((k:ℚ)+1)*(orderFactor m k)^k*(10^9*sourceCap E.H)^16/(n:ℚ)^recordSize F := by
  intro m J P A
  let base (f : Bool):=frozenBase n b x F (selectedFree m n p b f) (selectedFree m n q b f)
  have size (f : Bool) : bounded (base f) 68 := by
    have fre (v : ThirdLayer.Site) : bounded (selectedFree m n v b f) 32 := by
      cases f
      · exact (free_degrees m rfl v b).1
      · exact (free_degrees m rfl v b).2
    intro t ht
    have smaller:=times_degree (record_degree ((grid n).filter (fun y=>aligned b x y=true)) F) (times_degree (fre p) (fre q)) t ht
    omega
  let C:=((68+3*k+2:ℕ):ℚ)^2
  let B:=(10^9*sourceCap E.H)^16*(4/(n:ℚ)^recordSize F)
  have bb (f): cost (base f) n≤B:=frozen_base_cost E α β x p q hp hq b hb F f
  have jLen : J.length≤4*m.dirs.length := by
    simp only [J,frozenSlots,List.length_append]
    have x:=slots_length p (keepForced b) m.dirs
    have y:=slots_length q (keepForced b) m.dirs
    omega
  have len (t : Test) (ht : t∈J) : ((grid n).filter (fun x=>x≠t.root ∧ aligned t.dir t.root x=true)).card≤n := by
    have inside : t.dir∈m.dirs := (List.mem_append.mp ht).elim (rem_dir _ _ _ t) (rem_dir _ _ _ t)
    apply (Finset.card_le_card ?_).trans (row_length E t.root t.dir inside)
    intro x hx;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2⟩
  have c1 : 1≤C := by apply one_le_pow₀;exact_mod_cast (show 1≤68+3*k+2 by omega)
  let T:=orderFactor m k^k
  have one (v : ℕ) (vv : v≤k) : (Bonferroni.binom J.length v:ℚ)*C^v≤T := order_count jLen vv C c1
  have tot : (∑v∈Finset.range k,(Bonferroni.binom J.length v:ℚ)*C^v)≤(k:ℚ)*T := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.range k) (fun v hv=>one v (Finset.mem_range.mp hv).le)
  have t0 : 0≤T := by dsimp [T,orderFactor];positivity
  have pre:=trunc_budget n E.positive m.heavy (base false) 68 k (size false) J len k le_rfl
  have endp:=order_budget n E.positive m.heavy (base true) 68 k (size true) J len k le_rfl
  have pt:=pre.trans (mul_le_mul tot (bb false) (budget_nonneg _ n) (mul_nonneg (Nat.cast_nonneg _) t0))
  have et:=endp.trans (mul_le_mul (one k le_rfl) (bb true) (budget_nonneg _ n) t0)
  exact (add_le_add pt et).trans_eq (by dsimp [B,T];ring)
end
end NoFourCircle.ThirdLayer.SquareReference
