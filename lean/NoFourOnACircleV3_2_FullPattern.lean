import NoFourOnACircleV3_2_Pattern
import NoFourOnACircleV3_2_ClippedHistories
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

namespace NoFourCircle.PaperPattern
open Finset RootTestVariance JointPattern JointPattern.Grid
open RowConditional RootTestGeometry OldHistoryClipping

abbrev Law := FiniteLaw GridPoint
abbrev Hist (L : Law) := Fin L.outcomes.length
def atom (L : Law) (i : Hist L) := L.outcomes.get i
def prob (L : Law) (i : Hist L) := L.mass (atom L i)
def old (L : Law) (i : Hist L) := (atom L i).toFinset

private theorem get_sum {α : Type*} (xs : List α) (f : α→ℚ) :
    (∑i : Fin xs.length, f (xs.get i))=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑i : Fin (xs.length+1), f ((x::xs).get i)) = _
    rw [Fin.sum_univ_succ]
    simp

theorem as_mean (L : Law) (f : List GridPoint→ℚ) :
    (∑i : Hist L,prob L i*f (atom L i))=mean L f :=
  get_sum L.outcomes (fun o=>L.mass o*f o)

theorem as_event (E M : List GridPoint) : event M.toFinset E.toFinset = occurs E M := by
  unfold event occurs
  have h : E.toFinset ⊆ M.toFinset ↔ E.all (fun x=>decide (x∈M))=true := by
    simp [Finset.subset_iff]
  by_cases k : E.toFinset⊆M.toFinset
  · rw [if_pos k,if_pos (h.mp k)]
  · rw [if_neg k,if_neg (fun hh=>k (h.mpr hh))]

theorem as_marginal (L : Law) (E : List GridPoint) :
    marginal Finset.univ (prob L) (old L) E.toFinset=inclusion L E := by
  unfold marginal inclusion
  simpa only [old,as_event] using as_mean L (occurs E)

theorem as_ok (n : ℕ) (ds E : List GridPoint) :
    compatible n ds.toFinset E.toFinset ↔ gridOK n ds E=true := by
  simp only [gridOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨sub,pair⟩
    have inBd (x) (hx : x∈E) : x∈board n := sub (List.mem_toFinset.mpr hx)
    refine ⟨fun x hx=>List.mem_toFinset.mp (inBd _ hx),?_⟩
    intro p hp q hq
    by_cases same : p=q
    · exact Or.inl same
    · exact Or.inr (fun d hd a=> (pair _ (List.mem_toFinset.mpr hp) _ (List.mem_toFinset.mpr hq) same) ⟨inBd _ hp,d,List.mem_toFinset.mpr hd,a⟩)
  · rintro ⟨sub,pair⟩
    refine ⟨fun x hx=> List.mem_toFinset.mpr (sub x (List.mem_toFinset.mp hx)),?_⟩
    rintro p hp q hq ne ⟨_,d,hd,z⟩
    exact (pair _ (List.mem_toFinset.mp hp) _ (List.mem_toFinset.mp hq)).resolve_left ne d (List.mem_toFinset.mp hd) z

theorem first_law (n cap : ℕ) (ds : List GridPoint) (L : Law) (μ eps : ℚ)
    (src : SourceLaw L (gridOK n ds) μ eps cap) (E : Finset GridPoint) (size : E.card≤cap)
    (ok : compatible n ds.toFinset E) :
    |marginal Finset.univ (prob L) (old L) E-μ^E.card|≤eps*μ^E.card := by
  classical
  let l:=E.toList
  have eq : l.toFinset=E := Finset.toList_toFinset E
  have len : l.length=E.card := Finset.length_toList E
  have m:=src l (Finset.nodup_toList E) (len ▸ size)
  have legal := (as_ok n ds l).mp (by rwa [eq])
  simp only [legal,if_true,reference,len] at m
  rw [←eq,as_marginal,eq]
  rw [abs_le]
  constructor <;> linarith only [m.1,m.2]

private theorem real_roots (n : ℕ) (ds : List GridPoint) (sp : ∀e,dir e∈ds) (Q : List GridPoint)
    (nd : Q.Nodup) (legal : compatible n ds.toFinset Q.toFinset) :
    (Q.flatMap rootLines).Pairwise distinctLines := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro r _
    simp only [rootLines,List.map_cons,List.map_nil,List.pairwise_cons,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,List.Pairwise.nil]
    simp [distinctLines]
  · apply List.Pairwise.imp_of_mem (p:=nd)
    intro p q hp hq ne l hl k hk
    have r (x : GridPoint) (b : Line) (hb : b∈rootLines x) : b.root=x := by
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hb;rfl
    by_cases same : l.direction=k.direction
    · right
      rw [r _ _ hl,r _ _ hk]
      exact fun par=>legal.2 _ (List.mem_toFinset.mpr hp) _ (List.mem_toFinset.mpr hq) ne ⟨legal.1 (List.mem_toFinset.mpr hp),dir l.direction,List.mem_toFinset.mpr (sp _),par⟩
    · exact Or.inl same

def raw (n : ℕ) (H : ℚ) (Q : List GridPoint) (o : List GridPoint) :=
  allWeight n H o.toFinset (Q.flatMap rootLines)

noncomputable def kernels (n : ℕ) (H : ℚ) (I Q : List GridPoint) :=
  pinnedKernel n H (splitLines n I.toFinset (Q.flatMap rootLines)).1

noncomputable def error (n cap : ℕ) (ds I Q : List GridPoint) (μ H eps : ℚ) : ℚ :=
  let pr:=splitLines n I.toFinset (Q.flatMap rootLines)
  H^pr.1.length*μ^I.length*((1+H)^pr.2.length*(eps+pr.2.length*(3*(cap*(ds.toFinset.card+1+1):ℕ)*H*μ))+pr.2.length*(μ*H))

/-- The four factors at every specified root are averaged simultaneously
under the very same finite first-matching law used by the sampler. -/
theorem old_kernel (n cap : ℕ) (ds : List GridPoint) (nz : ∀d∈ds,d.x≠0∨d.y≠0)
    (sp : ∀e,dir e∈ds) (L : Law) (μ H eps : ℚ) (mp : 0≤μ) (hp : 2<H) (ep : 0≤eps ∧ eps≤1)
    (small : (n:ℚ)*μ≤1) (tiny : μ*H≤1)
    (src : SourceLaw L (gridOK n ds) μ eps cap) (valid : ∀o∈L.outcomes,gridOK n ds o=true)
    (I Q : List GridPoint) (nI : I.Nodup) (nQ : Q.Nodup) (okI : gridOK n ds I=true) (okQ : gridOK n ds Q=true)
    (apart : ∀q∈Q,q∉I) (cut : I.length+(Q.flatMap rootLines).length≤cap) :
    |mean L (fun o=>occurs I o*raw n H Q o)-μ^I.length*kernels n H I Q|≤error n cap ds I Q μ H eps := by
  classical
  have ci:= (as_ok n ds I).mpr okI
  have cq:= (as_ok n ds Q).mpr okQ
  have li := List.toFinset_card_of_nodup nI
  have bound:= four_direction_grid_joint n cap ds.toFinset (fun d hd=>nz d (List.mem_toFinset.mp hd))
    (fun e=>List.mem_toFinset.mpr (sp e)) Finset.univ (prob L) (old L)
    (fun j _=>L.nonnegative _ (List.get_mem ..))
    (fun j _=>(as_ok n ds (atom L j)).mpr (valid _ (List.get_mem ..))) μ H eps mp hp ep.1 ep.2 small tiny
    (first_law n cap ds L μ eps src) I.toFinset Q ci (fun q hq=>⟨cq.1 (List.mem_toFinset.mpr hq),fun eq=>apart _ hq (List.mem_toFinset.mp eq)⟩)
    (real_roots n ds sp Q nQ cq) (by simpa only [li] using cut)
  have av:=as_mean L (fun o=>occurs I o*raw n H Q o)
  dsimp only at bound
  simp only [old,as_event,mul_assoc] at bound
  rw [←av]
  simpa only [raw,kernels,error,li,mul_assoc] using bound

private theorem ls_weight_bounds (n : ℕ) (ds : List GridPoint) (M : Finset GridPoint) (H : ℚ)
    (high : 2<H) (valid : compatible n ds.toFinset M) (sp : ∀e,dir e∈ds)
    (l : Line) :
    let x := 1+∑u∈(l.slot n H).line,(l.slot n H).coeff u*event M {u}
    0≤x ∧ x≤H := by
  classical
  have one := matched_carrier l (List.mem_toFinset.mpr (sp l.direction)) valid
  by_cases ex : (l.carrier n ∩ M).Nonempty
  · obtain ⟨u,hu⟩:=ex
    obtain ⟨hc,hm⟩:=Finset.mem_inter.mp hu
    dsimp only [Line.slot]
    rw [Finset.sum_eq_single_of_mem u hc]
    · by_cases d : u=l.root <;> simp [event,hm,d] <;> try linarith
      exact AxisAssignments.AllLine.grid_kernel_bounds n high l.root (dir l.direction) u
    · intro v hv ne
      have no : v∉M := fun h=>ne (Finset.card_le_one_iff.mp one (Finset.mem_inter.mpr ⟨hv,h⟩) hu)
      simp [event,no]
  · have z : (∑u∈(l.slot n H).line,(l.slot n H).coeff u*event M {u})=0 := Finset.sum_eq_zero (by
      intro u hu
      have no : u∉M := fun hm=>ex ⟨u,Finset.mem_inter.mpr ⟨hu,hm⟩⟩
      simp [event,no])
    dsimp only;rw [z,add_zero];constructor <;> linarith

private theorem prod_bounds (n : ℕ) (ds : List GridPoint) (M : Finset GridPoint) (H : ℚ) (hp : 2<H)
    (valid : compatible n ds.toFinset M) (sp : ∀e,dir e∈ds) (ls : List Line) :
    0≤allWeight n H M ls ∧ allWeight n H M ls≤H^ls.length := by
  induction ls with
  | nil => simp [allWeight,weight]
  | cons l ls ih =>
    obtain ⟨nn,up⟩:=ls_weight_bounds n ds M H hp valid sp l
    change 0≤_*allWeight n H M ls ∧ _*allWeight n H M ls≤H^(ls.length+1)
    rw [pow_succ,mul_comm (H^ls.length)]
    exact ⟨mul_nonneg nn ih.1,mul_le_mul up ih.2 ih.1 (by linarith)⟩

theorem root_lines_length (Q : List GridPoint) : (Q.flatMap rootLines).length=4*Q.length := by
  induction Q with
  | nil => rfl
  | cons p Q ih => simp [rootLines,List.flatMap_cons,ih,Nat.mul_succ]

private theorem product_error (J Z prior target a b e loss η : ℚ)
    (z : |Z-target|≤a) (ap : 0≤a) (bp : 0≤b)
    (ep : 0≤e ∧ e≤1) (pp : 0≤prior) (lp : 0≤loss) (eta : 0≤η)
    (low : (1-e)*b*(Z-prior*(η+loss))≤J) (up : J≤(1+e)*b*Z) :
    |J-b*target|≤b*((1+e)*a+e*target+prior*(η+loss)) := by
  obtain ⟨zl,zu⟩:=abs_le.mp z
  have lower := mul_le_mul_of_nonneg_left (show target-a-prior*(η+loss)≤Z-prior*(η+loss) by linarith)
    (mul_nonneg (sub_nonneg.mpr ep.2) bp)
  have upper := mul_le_mul_of_nonneg_left (show Z≤target+a by linarith) (mul_nonneg (by linarith [ep.1] : 0≤1+e) bp)
  have a1 := mul_nonneg (mul_nonneg bp ep.1) ap
  have a2 := mul_nonneg (mul_nonneg (mul_nonneg bp ep.1) pp) (add_nonneg eta lp)
  have a3 := mul_nonneg (mul_nonneg bp pp) (add_nonneg eta lp)
  rw [abs_le]
  constructor
  · linarith only [lower,low,a1,a2]
  · linarith only [upper,up,a3]

/-- Explicit remaining sampler obligations. On a good history the two inequalities
are precisely the fixed-history checked-thinning estimate. The loss is the
conditional mass of rejected histories, including geometric incompatibility. -/
structure SamplerBounds (L : Law) (I Q : List GridPoint) (n : ℕ) (H W S ε η δ : ℚ)
    (prior : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ) : Prop where
  rejected : mean (conditionalLaw L I prior) (fun o=>if good o then 0 else 1)≤δ
  checked : ∀o∈(conditionalLaw L I prior).outcomes,
    let t:=raw n H Q o/W^Q.length
    if good o then (1-ε)*S^Q.length*(t-η)≤v o ∧ v o≤(1+ε)*S^Q.length*t else v o=0

/-- The finite two-layer pattern inequality with the exact frozen kernel
product. Epsilon controls the actual first and second matching laws, eta
is the within-history thinning failure and delta the bad old-history mass.
There is no assumption about the joint average of the four directions. -/
theorem full_pattern (n cap : ℕ) (ds : List GridPoint) (nz : ∀d∈ds,d.x≠0∨d.y≠0)
    (sp : ∀e,dir e∈ds) (L : Law) (μ H W S eps ε η δ : ℚ) (mp : 0≤μ) (hp : 2<H) (wp : H^4≤W)
    (sp' : 0≤S) (ep : 0≤eps ∧ eps≤1) (e2 : 0≤ε ∧ ε≤1) (et : 0≤η) (dp : 0≤δ)
    (small : (n:ℚ)*μ≤1) (tiny : μ*H≤1)
    (src : SourceLaw L (gridOK n ds) μ eps cap) (valid : ∀o∈L.outcomes,gridOK n ds o=true)
    (I Q : List GridPoint) (nI : I.Nodup) (nQ : Q.Nodup) (okI : gridOK n ds I=true) (okQ : gridOK n ds Q=true)
    (apart : ∀q∈Q,q∉I) (cut : I.length+(Q.flatMap rootLines).length≤cap)
    (prior : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ)
    (sampler : SamplerBounds L I Q n H W S ε η δ prior good v) :
    let D:=W^Q.length
    let T:=μ^I.length*kernels n H I Q
    |mean L (fun o=>occurs I o*v o)-(S/W)^Q.length*T| ≤
      S^Q.length*((1+ε)*(error n cap ds I Q μ H eps/D)+ε*(T/D)+inclusion L I*(η+δ)) := by
  classical
  let D:=W^Q.length
  let T:=μ^I.length*kernels n H I Q
  have Hpos : 0<H := by linarith
  have Wpos : 0<W := (pow_pos Hpos _).trans_le wp
  have Dpos : 0<D := pow_pos Wpos _
  have tight:=old_kernel n cap ds nz sp L μ H eps mp hp ep small tiny src valid I Q nI nQ okI okQ apart cut
  let r := fun o=>raw n H Q o/D
  have wgt (o) (ho : o∈(conditionalLaw L I prior).outcomes) : 0≤r o ∧ r o≤1 := by
    have wo:=valid o (List.mem_filter.mp ho).1
    obtain ⟨nn,hh⟩:=prod_bounds n ds o.toFinset H hp ((as_ok ..).mpr wo) sp (Q.flatMap rootLines)
    refine ⟨div_nonneg nn Dpos.le,(div_le_one Dpos).mpr ?_⟩
    rw [root_lines_length,pow_mul] at hh
    exact hh.trans (pow_le_pow_left₀ (pow_nonneg Hpos.le _) wp _)
  have out:=joint_old_law L I prior good r v (S^Q.length) ε η δ (pow_nonneg sp' _) e2 et wgt sampler.rejected sampler.checked
  have eq : mean L (fun o=>occurs I o*r o)=mean L (fun o=>occurs I o*raw n H Q o)/D := by
    rw [←as_mean,←as_mean,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [r];ring
  dsimp only at out
  rw [eq] at out
  have err := (abs_nonneg _).trans tight
  have app : |mean L (fun o=>occurs I o*raw n H Q o)/D-T/D|≤ error n cap ds I Q μ H eps / D := by
    rw [←sub_div,abs_div,abs_of_pos Dpos];exact div_le_div_of_nonneg_right tight Dpos.le
  have final:=product_error _ _ (inclusion L I) _ _ _ _ δ η app (div_nonneg err Dpos.le)
    (pow_nonneg sp' _) e2 prior.le dp et out.1 out.2
  dsimp only
  change |mean L (fun o=>occurs I o*v o)-(S/W)^Q.length*T|≤_
  rw [div_pow,div_mul_eq_mul_div,mul_div_assoc]
  exact final


namespace Rejection
open Filter
open History Codegree SharedAxes

inductive ResourcePair where
  | lineAxis (carrier : Finset GridPoint) (a : ProbeGraph.Axis)
  | twoAxes (a b : ProbeGraph.Axis)

def admissibleResource (n : ℕ) : ResourcePair→Prop
  | .lineAxis L _ => L.card≤n
  | .twoAxes a b => a≠b

noncomputable def count (n : ℕ) (M : Finset GridPoint) : ResourcePair→ℕ
  | .lineAxis line a => (active (oneRoots n line a) (mirror n a) M).card
  | .twoAxes a b => (active (twoRoots n a b) (fun p=>mirror n a p∪mirror n b p) M).card

def selfHit (Q M : Finset GridPoint) := ∃q∈Q,q∈M
def conflictHit (n : ℕ) (axes : Finset ProbeGraph.Axis) (pq : GridPoint×GridPoint) (M : Finset GridPoint) :=
  ∃uv∈options n axes pq.1 pq.2,uv.1∈M ∧ uv.2∈M

private theorem or_le {α Ω : Type*} [DecidableEq α] (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (E : Finset α) (w0 : ∀o∈out,0≤w o) (p q : Ω→Prop) :
    badMass out w M E (fun o=>p o ∨ q o) ≤ badMass out w M E p+badMass out w M E q := by
  classical
  unfold badMass;rw [←Finset.sum_add_distrib];apply Finset.sum_le_sum
  intro o ho
  have nonneg : 0≤w o*event (M o) E := mul_nonneg (w0 o ho) (by unfold event;split <;> norm_num)
  by_cases a : p o <;> by_cases b : q o <;> simp [a,b,nonneg]

private theorem monotone_bad {α Ω : Type*} [DecidableEq α] (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (E : Finset α) (w0 : ∀o∈out,0≤w o) (p q : Ω→Prop) (imp : ∀o∈out,p o → q o) :
    badMass out w M E p≤badMass out w M E q := by
  classical
  unfold badMass;apply Finset.sum_le_sum;intro o ho
  by_cases a : p o
  · rw [if_pos a,if_pos (imp o ho a)]
  · rw [if_neg a]; split <;> first | exact mul_nonneg (w0 o ho) (by unfold event;split <;> norm_num) | rfl

theorem atom_upper (n cap : ℕ) (ds : List GridPoint) (L : Law) (μ eps : ℚ) (mp : 0≤μ) (e : eps≤1)
    (src : SourceLaw L (gridOK n ds) μ eps cap) (S : Finset GridPoint) (hs : S.card≤cap) :
    marginal Finset.univ (prob L) (old L) S≤2*μ^S.card := by
  classical
  by_cases good : compatible n ds.toFinset S
  · have q:= (abs_le.mp (first_law n cap ds L μ eps src S hs good)).2
    have cap:=mul_le_mul_of_nonneg_right e (pow_nonneg mp S.card)
    linarith
  · let s:=S.toList
    have hs' : s.length=S.card := Finset.length_toList _
    have eq : s.toFinset=S := Finset.toList_toFinset S
    have bad : gridOK n ds s=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact good (eq ▸ ((as_ok n ds s).mpr h))
    have h := src s (Finset.nodup_toList _) (hs' ▸ hs)
    rw [bad] at h
    rw [←eq,as_marginal,h,eq]
    positivity

private theorem old_hit (L : Law) (I Q : Finset GridPoint)
    (μ : ℚ) (C : ℚ) (cap : ℕ) (cut : I.card+1≤cap)
    (upper : ∀F : Finset GridPoint,F.card≤cap→marginal Finset.univ (prob L) (old L) F≤C*μ^F.card)
    (free : Disjoint I Q) :
    badMass Finset.univ (prob L) (old L) I (fun o=>selfHit Q (old L o))≤Q.card*(C*μ^(I.card+1)) := by
  classical
  have w0 (i : Hist L) (_ : i∈Finset.univ) : 0≤prob L i := L.nonnegative _ (List.get_mem ..)
  have h:= union_bound Finset.univ (prob L) (old L) I w0 Q (fun q o=>q∈old L o)
  refine h.trans ((Finset.sum_le_sum (g:=fun _=>C*μ^(I.card+1)) ?_).trans_eq (by simp) : _≤(Q.card:ℚ)*(C*μ^(I.card+1)))
  intro q hq
  have eq : badMass Finset.univ (prob L) (old L) I (fun o=>q∈old L o) =
      marginal Finset.univ (prob L) (old L) (insert q I) := by
    unfold badMass marginal; apply Finset.sum_congr rfl;intro o _
    by_cases p : q∈old L o <;> simp [event,p,Finset.insert_subset_iff]
  rw [eq]
  have len:=Finset.card_insert_of_notMem (fun hi=>Finset.disjoint_left.mp free hi hq)
  simpa [len] using upper (insert q I) (by simpa [len] using cut)

def geomBad (n : ℕ) (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) (Q M : Finset GridPoint) :=
  (∃r∈res,(n:ℝ)^(1/10:ℝ)<count n M r) ∨ selfHit Q M ∨ ∃pq∈Q.offDiag,conflictHit n axes pq M

noncomputable def allowance (n : ℕ) (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis)
    (I Q : Finset GridPoint) (μ : ℚ) :=
  (res.card:ℚ)*((3:ℚ)^40*(2*μ^I.card)/(n:ℚ)^4) + Q.card*(2*μ^(I.card+1)) +
  Q.offDiag.card*(2*μ^I.card*(2*I.card*μ+axes.card*μ^2))

/-- All codegree failures, already-old candidates and unintended shared
bisectors have their original joint probability estimated at once on E_I.
The only exclusion is a geometrical hypothesis on the prescribed pattern:
the two partners at one queried bisector cannot both already be in I. -/
theorem geometric_losses :
    ∀ᶠ n : ℕ in Filter.atTop,∀ (cap : ℕ) (ds : List GridPoint) (L : Law) (μ eps : ℚ),
      0≤μ → (n:ℚ)*μ≤1 → eps≤1 → SourceLaw L (gridOK n ds) μ eps cap →
      ∀(res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) (I Q : Finset GridPoint),
      (∀r∈res,admissibleResource n r) → I.card≤⌊Real.log (n:ℝ)/100000⌋₊ → I.card+80≤cap → Disjoint I Q →
      (∀pq∈Q.offDiag,∀uv∈options n axes pq.1 pq.2,uv.1∈I → uv.2∉I) →
      badMass Finset.univ (prob L) (old L) I (fun o=>geomBad n res axes Q (old L o))≤allowance n res axes I Q μ := by
  classical
  filter_upwards [cutoff_40,Filter.eventually_ge_atTop (1:ℕ)] with n threshold npos
  intro cap ds L μ eps mp nm es src res axes I Q legal small cut dis pins
  have w0 (i : Hist L) (_ : i∈Finset.univ) : 0≤prob L i := L.nonnegative _ (List.get_mem ..)
  have upper := atom_upper n cap ds L μ eps mp es src
  have c := or_le Finset.univ (prob L) (old L) I w0
    (fun o=>∃r∈res,(n:ℝ)^(1/10:ℝ)<count n (old L o) r)
    (fun o=>selfHit Q (old L o) ∨ ∃pq∈Q.offDiag,conflictHit n axes pq (old L o))
  have sup := or_le Finset.univ (prob L) (old L) I w0 (fun o=>selfHit Q (old L o)) (fun o=>∃pq∈Q.offDiag,conflictHit n axes pq (old L o))
  have shared := union_bound Finset.univ (prob L) (old L) I w0 Q.offDiag (fun pq o=>conflictHit n axes pq (old L o))
  have oneShared (pq) (h : pq∈Q.offDiag) := overlap_mass n cap axes pq.1 pq.2 (Finset.mem_offDiag.mp h).2.2 Finset.univ (prob L) (old L) w0 2 μ (by norm_num) mp I (by omega) upper (pins pq h)
  have Qloss := ((shared.trans (Finset.sum_le_sum oneShared)).trans_eq (by simp) :
    badMass Finset.univ (prob L) (old L) I (fun o=>∃pq∈Q.offDiag,conflictHit n axes pq (old L o))≤Q.offDiag.card*(2*μ^I.card*(2*I.card*μ+axes.card*μ^2)))
  have hit:=old_hit L I Q μ 2 cap (by omega) upper dis
  let cc:=fun (r : ResourcePair) (i : Hist L)=>(n:ℝ)^(1/10:ℝ)<count n (old L i) r
  have union:=union_bound Finset.univ (prob L) (old L) I w0 res cc
  have one (r) (hr : r∈res) : badMass Finset.univ (prob L) (old L) I (cc r)≤(3:ℚ)^40*(2*μ^I.card)/(n:ℚ)^4 := by
    have np : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
    apply (le_div_iff₀ (pow_pos np 4)).mpr
    rw [mul_comm]
    have facts := paper_codegrees_at n threshold cap μ 2 mp (by norm_num) nm Finset.univ (prob L) (old L) w0 upper I small cut
    cases r with
    | lineAxis line axis => exact facts.1 line axis (legal _ hr)
    | twoAxes A B => exact facts.2 A B (legal _ hr)
  have drop:=(union.trans (Finset.sum_le_sum one)).trans_eq (by simp : (∑_∈res,(3:ℚ)^40*(2*μ^I.card)/(n:ℚ)^4)=res.card*((3:ℚ)^40*(2*μ^I.card)/(n:ℚ)^4))
  exact (c.trans (add_le_add drop (sup.trans (add_le_add hit Qloss)))).trans_eq (by unfold allowance;ring)
/-- Change from the indexed finite outcome space to the conditional first-layer
law without losing multiplicities when a list-valued history occurs twice. -/
private theorem posterior (L : Law) (I : List GridPoint) (B : List GridPoint→Prop) (ip : 0 < inclusion L I) [DecidablePred B] :
    badMass Finset.univ (prob L) (old L) I.toFinset (fun i=>B (atom L i)) =
      inclusion L I*mean (conditionalLaw L I ip) (fun o=>if B o then 1 else 0) := by
  classical
  rw [←restrict_mean L I _ ip,←as_mean]
  unfold badMass
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [old]
  by_cases h : B (atom L i) <;> simp [h,as_event]

/-- The runtime rejects an old history only when clipping or one of the
finite geometric tests excludes a requested site. -/
structure Checks (L : Law) (I Q : List GridPoint) (n : ℕ) (H W S ε η κ : ℚ)
    (ip : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ)
    (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) where
  clip : List GridPoint→Bool
  clipped : mean (conditionalLaw L I ip) (fun o=>if clip o then 1 else 0)≤κ
  covered : ∀o∈(conditionalLaw L I ip).outcomes,good o=false → clip o=true ∨ geomBad n res axes Q.toFinset o.toFinset
  checked : ∀o∈(conditionalLaw L I ip).outcomes,
    let t:=raw n H Q o/W^Q.length
    if good o then (1-ε)*S^Q.length*(t-η)≤v o ∧ v o≤(1+ε)*S^Q.length*t else v o=0

private theorem comparison (L : Law) (f g : List GridPoint→ℚ) (h : ∀o∈L.outcomes,f o≤g o) :
    mean L f≤mean L g := by
  rw [←as_mean,←as_mean]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h (atom L i) (List.get_mem ..)) (L.nonnegative _ (List.get_mem ..)))

private theorem linear (L : Law) (f g : List GridPoint→ℚ) : mean L (fun o=>f o+g o)=mean L f+mean L g := by
  rw [←as_mean,←as_mean,←as_mean]
  simp only [mul_add,Finset.sum_add_distrib]

private theorem combine (n : ℕ) (L : Law) (I Q : List GridPoint) (H W S ε η κ μ : ℚ)
    (ip : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ)
    (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis)
    (h : Checks L I Q n H W S ε η κ ip good v res axes)
    (geo : badMass Finset.univ (prob L) (old L) I.toFinset (fun i=> geomBad n res axes Q.toFinset (old L i)) ≤allowance n res axes I.toFinset Q.toFinset μ) :
    SamplerBounds L I Q n H W S ε η (κ+allowance n res axes I.toFinset Q.toFinset μ/inclusion L I) ip good v := by
  classical
  let bad := fun o : List GridPoint=>geomBad n res axes Q.toFinset o.toFinset
  let M:=conditionalLaw L I ip
  have g : mean M (fun o=>if bad o then 1 else 0)≤allowance n res axes I.toFinset Q.toFinset μ/inclusion L I := by
    apply (le_div_iff₀ ip).mpr
    rw [mul_comm]
    rw [←posterior L I bad ip]
    exact geo
  refine ⟨?_,h.checked⟩
  have bound := comparison M (fun o=>if good o then (0:ℚ) else 1)
    (fun o=>(if h.clip o then 1 else 0)+(if bad o then 1 else 0)) (by
      intro o ho
      cases y : good o with
      | true => simp only [y,if_true];split <;> split <;> norm_num
      | false =>
        rcases h.covered o ho y with c|b
        · simp only [y,c,Bool.false_eq_true,if_false,if_true];split <;> norm_num
        · have z : bad o := b
          simp only [y,z,Bool.false_eq_true,if_false,if_true];split <;> norm_num)
  rw [linear] at bound
  exact bound.trans (add_le_add h.clipped g)

set_option maxHeartbeats 800000 in
/-- The finite Section 3 estimate after inserting all geometric bad-history
terms. The remaining history-specific inputs are the *clipping-only* mean
bound, recognition that the geometric tests cover rejected histories, and
the within-history sampler inequality. -/
theorem full_pattern_from_checks :
    ∀ᶠ n : ℕ in Filter.atTop,∀ (cap : ℕ) (ds : List GridPoint) (L : Law) (μ H W S eps ε η κ : ℚ)
    (_nz : ∀d∈ds,d.x≠0∨d.y≠0) (_sp : ∀e,dir e∈ds), 0≤μ → 2<H → H^4≤W →
    0≤S → (0≤eps ∧ eps≤1) → (0≤ε ∧ ε≤1) → 0≤η → 0≤κ → (n:ℚ)*μ≤1 → μ*H≤1 →
    SourceLaw L (gridOK n ds) μ eps cap → (∀o∈L.outcomes,gridOK n ds o=true) →
    ∀ (I Q : List GridPoint),I.Nodup → Q.Nodup → gridOK n ds I=true → gridOK n ds Q=true →
    (∀q∈Q,q∉I) → I.length+(Q.flatMap rootLines).length≤cap → I.length+80≤cap →
    I.length≤⌊Real.log (n:ℝ)/100000⌋₊ →
    ∀(prior : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ)
      (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis),
    (∀r∈res,admissibleResource n r) →
    (∀pq∈Q.toFinset.offDiag,∀uv∈options n axes pq.1 pq.2,uv.1∈I.toFinset → uv.2∉I.toFinset) →
    Checks L I Q n H W S ε η κ prior good v res axes →
    let D:=W^Q.length
    let T:=μ^I.length*kernels n H I Q
    let δ:=κ+allowance n res axes I.toFinset Q.toFinset μ/inclusion L I
    |mean L (fun o=>occurs I o*v o)-(S/W)^Q.length*T| ≤
      S^Q.length*((1+ε)*(error n cap ds I Q μ H eps/D)+ε*(T/D)+inclusion L I*(η+δ)) := by
  classical
  filter_upwards [geometric_losses] with n geo
  intro cap ds L μ H W S eps ε η κ nz sp mp hp wp sp' ep e2 et kp small tiny src valid I Q nI nQ okI okQ apart cut upto pr prior good v res axes lega pins chk
  have plen:=List.toFinset_card_of_nodup nI
  have dis : Disjoint I.toFinset Q.toFinset := Finset.disjoint_left.mpr
    (fun x hi hq=>apart _ (List.mem_toFinset.mp hq) (List.mem_toFinset.mp hi))
  have cmp1 : I.toFinset.card ≤ ⌊Real.log (n:ℝ)/100000⌋₊ := Eq.subst (motive:=fun m=>m≤_) plen.symm pr
  have cmp2 : I.toFinset.card+80≤cap := Eq.subst (motive:=fun m=>m+80≤cap) plen.symm upto
  have g:=geo cap ds L μ eps mp small ep.2 src res axes I.toFinset Q.toFinset lega cmp1 cmp2 dis pins
  have zero := (Finset.sum_nonneg (fun i (_ : i ∈(Finset.univ : Finset (Hist L))) =>
    show (0:ℚ) ≤ (if geomBad n res axes Q.toFinset (old L i) then prob L i*event (old L i) I.toFinset else 0) by
      split <;> first | exact mul_nonneg (L.nonnegative _ (List.get_mem ..)) (by unfold event;split <;> norm_num) | rfl)).trans g
  have dp:= add_nonneg kp (div_nonneg zero prior.le)
  exact full_pattern n cap ds nz sp L μ H W S eps ε η _ mp hp wp sp' ep e2 et dp small tiny src valid I Q nI nQ okI okQ apart cut prior good v (combine n L I Q H W S ε η κ μ prior good v res axes chk g)

namespace Pools
open SharedAxes Codegree

def axis (d : GridPoint) (c : ℤ) : ProbeGraph.Axis := fun z=>d.x*z.1+d.y*z.2=c

def polar (d p u : GridPoint) := d.x*(p.x+u.x)+d.y*(p.y+u.y)

def intercept (d p : GridPoint) := d.x*p.y-d.y*p.x

private theorem algebraic_axis {d p u : GridPoint} (nonzero : d.x≠0∨d.y≠0) (ne : p≠u)
    (along : parallel d p u) : ProbeGraph.axisOf (site p) (site u)=axis d (polar d p u) := by
  funext z
  apply propext
  let x := u.x-p.x
  let y := u.y-p.y
  let A := z.1-(p.x+u.x)
  let B := z.2-(p.y+u.y)
  have perp : d.x*y=d.y*x := along
  have neq : x≠0 ∨ y≠0 := by
    by_contra! h
    apply ne
    cases p;cases u;dsimp [x,y] at *;congr 1 <;> omega
  have left : ProbeGraph.axisOf (site p) (site u) z ↔ x*A+y*B=0 := by
    unfold ProbeGraph.axisOf;dsimp only [site,x,y,A,B];ring_nf
  have right : axis d (polar d p u) z ↔ d.x*A+d.y*B=0 := by
    dsimp [axis,polar,A,B];constructor <;> intro h <;> linarith only [h]
  rw [left,right]
  constructor
  · intro h
    rcases neq with nx|ny
    · apply (Int.mul_eq_zero.mp (show x*(d.x*A+d.y*B)=0 by linear_combination d.x*h-B*perp)).resolve_left nx
    · apply (Int.mul_eq_zero.mp (show y*(d.x*A+d.y*B)=0 by linear_combination d.y*h+A*perp)).resolve_left ny
  · intro h
    rcases nonzero with nx|ny
    · apply (Int.mul_eq_zero.mp (show d.x*(x*A+y*B)=0 by linear_combination x*h+B*perp)).resolve_left nx
    · apply (Int.mul_eq_zero.mp (show d.y*(x*A+y*B)=0 by linear_combination y*h-A*perp)).resolve_left ny

def labels (R n : ℕ) : Finset ℤ := Finset.Icc (-(4*(R:ℤ)*n)) (4*(R:ℤ)*n)

theorem label_count (R n : ℕ) : (labels R n).card=8*R*n+1 := by
  unfold labels; rw [Int.card_Icc]
  have t : (4*(R:ℤ)*n+1- -(4*(R:ℤ)*n))=((8*R*n+1:ℕ):ℤ) := by push_cast;ring
  rw [t];exact Int.toNat_natCast _

def small (R : ℕ) (d : GridPoint) := |d.x|≤(R:ℤ) ∧ |d.y|≤(R:ℤ)

private theorem xy {n : ℕ} {p : GridPoint} (h : p∈board n) :
    0≤p.x ∧ p.x≤(n:ℤ) ∧ 0≤p.y ∧ p.y≤(n:ℤ) := by
  obtain ⟨a,b,c,e⟩:=mem_rectanglePoints_iff.mp (List.mem_toFinset.mp h : p∈squarePoints n)
  exact ⟨a,b.le,c,e.le⟩

private theorem mul_cap {n R k d : ℤ} (nk : 0≤k) (sz : k≤n) (hp : |d|≤R) :
    |d*k|≤R*n := by
  rw [abs_mul,abs_of_nonneg nk]
  exact mul_le_mul hp sz nk ((abs_nonneg _).trans hp)

theorem polar_in {n R : ℕ} {d p u : GridPoint} (pd : small R d) (P : p∈board n) (U : u∈board n) :
    polar d p u ∈ labels R n := by
  apply Finset.mem_Icc.mpr
  obtain ⟨px,pX,py,pY⟩:=xy P
  obtain ⟨ux,uX,uy,uY⟩:=xy U
  have x:=mul_cap (add_nonneg px ux) (show p.x+u.x≤2*(n:ℤ) by omega) pd.1
  have y:=mul_cap (add_nonneg py uy) (show p.y+u.y≤2*(n:ℤ) by omega) pd.2
  have z:=(abs_add_le ..).trans (add_le_add x y)
  have endp : |polar d p u| ≤ 4*(R:ℤ)*n := by unfold polar;linarith only [z]
  exact abs_le.mp endp

theorem intercept_in {n R : ℕ} {d p : GridPoint} (pd : small R d) (P : p∈board n) :
    intercept d p∈labels R n := by
  apply Finset.mem_Icc.mpr
  obtain ⟨px,pX,py,pY⟩:=xy P
  have x:=mul_cap py pY pd.1
  have y:=mul_cap px pX pd.2
  have z:=(abs_sub (d.x*p.y) (d.y*p.x)).trans (add_le_add x y)
  have endp : |intercept d p| ≤ 4*(R:ℤ)*n := by unfold intercept;linarith only [z,show 0≤(R:ℤ)*n by positivity]
  exact abs_le.mp endp

def line (n : ℕ) (d : GridPoint) (c : ℤ) := (board n).filter (fun p=>intercept d p=c)

theorem line_card (n : ℕ) (d : GridPoint) (nz : d.x≠0 ∨ d.y≠0) (c : ℤ) : (line n d c).card≤n := by
  by_cases e : (line n d c).Nonempty
  · obtain ⟨p,hp⟩:=e
    have t:=(Finset.mem_filter.mp hp).2
    have sub : line n d c ⊆ (lineSites n d p).toFinset := by
      intro q hq
      obtain ⟨boardq,same⟩:=Finset.mem_filter.mp hq
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_toFinset.mp boardq,decide_eq_true ?_⟩
      unfold parallel;unfold intercept at same t;linarith only [same,t]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (line_choice_count p d nz))
  · rw [Finset.not_nonempty_iff_eq_empty.mp e];simp

noncomputable def axes (ds : Finset GridPoint) (R n : ℕ) : Finset ProbeGraph.Axis := by
  classical
  exact (ds ×ˢ labels R n).image (fun z=>axis z.1 z.2)

noncomputable def lines (ds : Finset GridPoint) (R n : ℕ) : Finset (Finset GridPoint) :=
  (ds ×ˢ labels R n).image (fun z=>line n z.1 z.2)

theorem axis_in {n R : ℕ} {d p u : GridPoint} (ds : Finset GridPoint) (hd : d∈ds) (nz : d.x≠0 ∨ d.y≠0)
    (pd : small R d) (P : p∈board n) (U : u∈board n) (ne : p≠u) (along : parallel d p u) :
    ProbeGraph.axisOf (site p) (site u)∈axes ds R n := by
  classical
  rw [algebraic_axis nz ne along]
  exact Finset.mem_image.mpr ⟨(d,polar d p u),Finset.mem_product.mpr ⟨hd,polar_in pd P U⟩,rfl⟩

theorem line_in {n R : ℕ} {d p : GridPoint} (ds : Finset GridPoint) (hd : d∈ds)
    (pd : small R d) (P : p∈board n) : line n d (intercept d p) ∈lines ds R n :=
  Finset.mem_image.mpr ⟨(d,intercept d p),Finset.mem_product.mpr ⟨hd,intercept_in pd P⟩,rfl⟩

noncomputable def resources (ds : Finset GridPoint) (R n : ℕ) : Finset ResourcePair := by
  classical
  let a:=axes ds R n
  exact ((lines ds R n ×ˢ a).image (fun p=>ResourcePair.lineAxis p.1 p.2))∪
    (a.offDiag.image (fun p=>ResourcePair.twoAxes p.1 p.2))

theorem admissible (ds : Finset GridPoint) (R n : ℕ) (nz : ∀d∈ds,d.x≠0∨d.y≠0) :
    ∀r∈resources ds R n,admissibleResource n r := by
  classical
  intro r hr
  rcases Finset.mem_union.mp hr with s|s
  · obtain ⟨⟨L,A⟩,h,rfl⟩:=Finset.mem_image.mp s
    obtain ⟨⟨d,c⟩,e,rfl⟩:=Finset.mem_image.mp (Finset.mem_product.mp h).1
    exact line_card _ _ (nz _ (Finset.mem_product.mp e).1) _
  · obtain ⟨⟨A,B⟩,h,rfl⟩:=Finset.mem_image.mp s
    exact (Finset.mem_offDiag.mp h).2.2

theorem geometric_counts (ds : Finset GridPoint) {R n : ℕ} (hr : 1≤R) (hn : 1≤n)
    (sz : ∀d∈ds,small R d) :
    (axes ds R n).card≤81*n*R^3 ∧ (resources ds R n).card≤13122*n^2*R^6 := by
  classical
  let side:=Finset.Icc (-(R:ℤ)) (R:ℤ)
  have sc : side.card=2*R+1 := by
    dsimp only [side];rw [Int.card_Icc]
    omega
  have dc : ds.card≤(2*R+1)^2 := by
    have inj : Function.Injective (fun p : GridPoint=>(p.x,p.y)) := by
      rintro ⟨x,y⟩ ⟨u,v⟩ e;simpa using e
    have each : Set.MapsTo (fun p : GridPoint=>(p.x,p.y)) (ds : Set GridPoint) ((side ×ˢ side : Finset _) : Set _) := by
      intro p hp
      change (p.x,p.y) ∈ side ×ˢ side
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (sz p hp).1),Finset.mem_Icc.mpr (abs_le.mp (sz p hp).2)⟩
    simpa [Finset.card_product,sc,pow_two] using (Finset.card_le_card_of_injOn _ each inj.injOn)
  let j:=ds.card*(labels R n).card
  have J : j≤81*n*R^3 := by
    have A : 2*R+1≤3*R := by omega
    have B : 8*R*n+1≤9*R*n := by nlinarith [Nat.mul_le_mul hr hn]
    dsimp [j];rw [label_count]
    have g:=Nat.mul_le_mul (dc.trans (Nat.pow_le_pow_left A 2)) B
    nlinarith only [g]
  have ac : (axes ds R n).card≤j := by simpa [axes,j] using (Finset.card_image_le (s:=ds ×ˢ labels R n) (f:=fun z=>axis z.1 z.2))
  have lc : (lines ds R n).card≤j := by simpa [lines,j] using (Finset.card_image_le (s:=ds ×ˢ labels R n) (f:=fun z=>line n z.1 z.2))
  refine ⟨ac.trans J,?_⟩
  let a:=axes ds R n
  have ofd : a.offDiag.card≤a.card*a.card := by
    have sub : a.offDiag⊆a ×ˢ a := fun x hx=>Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1,(Finset.mem_offDiag.mp hx).2.1⟩
    exact (Finset.card_le_card sub).trans_eq (Finset.card_product ..)
  have m1 : ((lines ds R n ×ˢ a).image (fun p=>ResourcePair.lineAxis p.1 p.2)).card≤j*j :=
    (Finset.card_image_le).trans (by rw [Finset.card_product];exact Nat.mul_le_mul lc ac)
  have m2 : (a.offDiag.image (fun p=>ResourcePair.twoAxes p.1 p.2)).card≤j*j :=
    (Finset.card_image_le).trans (ofd.trans (Nat.mul_le_mul ac ac))
  have h := (Finset.card_union_le ..).trans (Nat.add_le_add m1 m2)
  have k:= Nat.mul_le_mul J J
  change _≤13122*n^2*R^6
  exact h.trans (by nlinarith only [k])

end Pools

end Rejection

end NoFourCircle.PaperPattern
