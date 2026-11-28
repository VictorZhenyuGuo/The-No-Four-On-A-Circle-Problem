import NoFourOnACircleV3_2_OriginalSelectors
import NoFourOnACircleV3_2_PaperChargedTables
import NoFourOnACircleV3_2_OrdinaryCancellation
import Mathlib.Data.List.Sublists

/-! # The indexed fixed-order slices of the actual Bonferroni polynomials -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

def slice {ι : Type*} (J : List ι) (v : ℕ) (f : List ι→ℚ) := ((J.sublistsLen v).map f).sum

def truncatedSlices {ι : Type*} (J : List ι) (k : ℕ) (f : List ι→ℚ) :=
  ∑v∈Finset.range k,(-1:ℚ)^v*slice J v f

private theorem left_sum {ι} (J : List ι) (c : ℚ) (f : ι→ℚ) :
    (J.map (fun x=>c*f x)).sum=c*(J.map f).sum:=by
  induction J with
  | nil=>simp
  | cons x X ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem order_as_slices {ι} (read : ι→Test) (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly)
    (J : List ι) (v : ℕ) (S T : List Site) :
    eval S T (orderPoly board heavy P (J.map read) v)=slice J v (fun L=>eval S T (fixedOrder board heavy P (L.map read))) :=by
  induction J generalizing v with
  | nil=>cases v <;> simp [slice,orderPoly,fixedOrder,eval]
  | cons i J ih=>cases v with
    | zero=>simp [slice,orderPoly,fixedOrder]
    | succ v=>
      have app (U V : Poly) : eval S T (U++V)=eval S T U+eval S T V:=by simp [eval]
      rw [List.map_cons,orderPoly,app,eval_times,ih,ih]
      simp only [slice,List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.map_cons,fixedOrder,List.foldr_cons,eval_times,left_sum]

theorem trunc_as_slices {ι} (read : ι→Test) (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly)
    (J : List ι) (k : ℕ) (S T : List Site) :
    eval S T (truncPoly board heavy P (J.map read) k)=truncatedSlices J k (fun L=>eval S T (fixedOrder board heavy P (L.map read))) :=by
  induction k with
  | zero=>simp [truncatedSlices,truncPoly,eval]
  | succ k ih=>
    have app (U V : Poly) : eval S T (U++V)=eval S T U+eval S T V:=by simp [eval]
    rw [truncPoly,app,eval_times,scalar_eval,ih,order_as_slices]
    simp only [truncatedSlices,Finset.sum_range_succ]

theorem line_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (S T : List Site)
    (h : History n (model E) S T) (p : Site) (D : List Direction) (on : ∀d∈D,d∈(model E).dirs) :
    0≤eval S T (lineProduct (model E) (grid n) p D):=by
  let m:=model E
  have ln (D : List Direction) (on : ∀d∈D,d∈m.dirs) : 0≤eval S T (lineProduct m (grid n) p D):=by
    induction D with
    | nil=>simp [lineProduct,scalar_eval]
    | cons d D ih=>
      have hd:=on _ List.mem_cons_self
      change 0≤eval S T (times _ (lineProduct m (grid n) p D))
      rw [eval_times,eval_full_line _ _ d p _ _ _ h.first h.second (h.line₁ p d hd) (h.line₂ p d hd) h.axes]
      apply mul_nonneg _ (ih (fun v hv=>on v (List.mem_cons_of_mem d hv)))
      apply mul_nonneg (square_response E w.first w.second ..).1
      have gates (A : List Axis) : 0≤(A.map (vacancy m.heavy S T)).prod:=by
        induction A with
        | nil=>simp
        | cons a A ih=>apply mul_nonneg _ ih;unfold vacancy;split <;> norm_num
      apply gates
  exact ln D on

private theorem kept_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (S T : List Site)
    (h : History n (model E) S T) (e : Chord) (hp : e.1∈grid n) (u : Direction→Bool) :
    0≤eval S T (keptRoot (model E) n e u):=by
  let m:=model E
  have pos:=square_G_pos E w.first w.second e.1 hp
  have lp:=line_nonnegative E w S T h e.1 (m.dirs.filter u) (fun _ hd=>(List.mem_filter.mp hd).1)
  simp only [keptRoot,eval_times,scalar_eval,old_eval,eval_singleton_empty]
  split <;> split <;> simp_all only [zero_mul,one_mul] <;> positivity

def fixedMean {c n} (E : Construction c n) (P : Poly) (T : List (Selector (R n))) : ℚ :=
  let X:=asExperiment E
  ∑j∈X.atoms,X.law.mass j*eval (X.first j) (X.second j) (fixedOrder (grid n) (model E).heavy P (T.map Selector.test))

def polyMean {c n} (E : Construction c n) (P : Poly) : ℚ :=
  let X:=asExperiment E
  ∑j∈X.atoms,X.law.mass j*eval (X.first j) (X.second j) P

theorem interchange {ι κ : Type*} (O : Finset ι) (μ : ι→ℚ) (J : List κ) (f : ι→κ→ℚ) :
    (∑j∈O,μ j*(J.map (f j)).sum)=(J.map (fun L=>∑j∈O,μ j*f j L)).sum:=by
  induction J with
  | nil=>simp
  | cons x X ih=>simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]

/-- The next term uses the actual absolute-root polynomial from Section 5.
Every realization has nonnegative physical weights, so its fixed-order
readout agrees exactly with the original positive root readout. -/
theorem original_pair_slices {c n} (E : Construction c n) (w : MomentPaperWindow E) (e f : Chord)
    (ep : e.1∈grid n) (fp : f.1∈grid n) (b : Direction) (k : ℕ) :
    let m:=model E;let keep:=keepForced b;let J:=allSelectors (R n) e f b
    let P:=times (keptRoot m n e keep) (keptRoot m n f keep)
    polyMean E (cutoffPair m n b k e f)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (nextPair m n b k e f)=slice J k (fixedMean E P) :=by
  intro m keep J P
  let X:=asExperiment E
  let Q:=times (absoluteRoot m n e keep) (absoluteRoot m n f keep)
  have slots:=original_slots e f b m (r:=R n) rfl
  let val (j : X.law.Ω) (L : List (Selector (R n))) :=eval (X.first j) (X.second j) (fixedOrder (grid n) m.heavy P (L.map Selector.test))
  have sv v : (∑j∈X.atoms,X.law.mass j*slice J v (val j))=slice J v (fixedMean E P):=interchange _ _ _ _
  have absEq (j : X.law.Ω) (L : List (Selector (R n))) : eval (X.first j) (X.second j)
      (fixedOrder (grid n) m.heavy Q (L.map Selector.test))=val j L:=by
    have hist:=physical_history X m rfl E.support j
    induction L with
    | nil=>
      have he : 0≤eval (X.first j) (X.second j) (keptRoot m n e keep):=kept_nonnegative E w _ _ hist e ep keep
      have hf : 0≤eval (X.first j) (X.second j) (keptRoot m n f keep):=kept_nonnegative E w _ _ hist f fp keep
      simp only [Q,val,P,List.map_nil,fixedOrder,List.foldr_nil,eval_times,absolute_root_eval hist,abs_of_nonneg he,abs_of_nonneg hf]
    | cons t L ih=>
      change eval _ _ (times _ (fixedOrder _ _ Q _))=eval _ _ (times _ (fixedOrder _ _ P _))
      rw [eval_times,eval_times,ih]
  constructor
  · change (∑j∈X.atoms,X.law.mass j*eval _ _ (truncPoly _ _ P _ k))=_
    rw [←slots]
    simp_rw [trunc_as_slices,truncatedSlices,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro v _
    rw [←sv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  · change (∑j∈X.atoms,X.law.mass j*eval _ _ (orderPoly _ _ Q _ k))=_
    rw [←slots]
    apply Eq.trans _ (sv k)
    apply Finset.sum_congr rfl
    intro j _
    rw [order_as_slices]
    exact congrArg (fun z : ℚ=>X.law.mass j*z) (congrArg (slice J k) (funext (absEq j)))

end
end NoFourCircle.ThirdLayer.MergedRootLines
