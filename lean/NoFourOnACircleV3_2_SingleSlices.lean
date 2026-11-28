import NoFourOnACircleV3_2_PairCutoffBudget

/-! # The single-root selectors and absolute next term in the physical population -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

def rootSelectors (r : ℕ) (p : Site) (b : Direction) := oneSelectors p b (List.finRange (inventory r).length)

theorem single_slots {r} (p : Site) (b : Direction) :
    (rootSelectors r p b).map Selector.test=remainingSlots p (keepForced b) (inventory r):=by
  have part (D : List (Index r)) : (oneSelectors p b D).map Selector.test=remainingSlots p (keepForced b) (D.map (direction r)):=by
    induction D with
    | nil=>rfl
    | cons i D ih=>cases test:keepForced b (direction r i) <;> simpa [oneSelectors,remainingSlots,test,Selector.test] using ih
  have eq : (List.finRange (inventory r).length).map (direction r)=inventory r:=by rw [List.finRange,List.map_ofFn];exact List.ofFn_get _
  rw [rootSelectors,part,eq]

theorem single_selector_size (r : ℕ) (p : Site) (b : Direction) :
    (rootSelectors r p b).length≤4*(SecondGeometry.directions r).card:=by
  have cap:=selector_count r (p,p) (p,p) b
  change (rootSelectors r p b++rootSelectors r p b).length≤_ at cap
  rw [List.length_append] at cap;omega

theorem fixed_base_congr (S T : List Site) (board : Finset Site) (heavy : Site→Site→Bool) (P Q : Poly)
    (same : eval S T P=eval S T Q) (L : List Test) :
    eval S T (fixedOrder board heavy P L)=eval S T (fixedOrder board heavy Q L):=by
  induction L with
  | nil=>exact same
  | cons t L ih=>change eval _ _ (times _ (fixedOrder _ _ P L))=eval _ _ (times _ (fixedOrder _ _ Q L));rw [eval_times,eval_times,ih]

/-- The integrated physical cutoff and its order-k remainder in any family
of actual indexed selectors. This also applies to two frozen roots. -/
theorem poly_slices {c n} (E : Construction c n) (P Q : Poly) (J : List (Selector (R n))) (k : ℕ)
    (same : let X:=asExperiment E;∀j,eval (X.first j) (X.second j) Q=eval (X.first j) (X.second j) P) :
    polyMean E (truncPoly (grid n) (model E).heavy P (J.map Selector.test) k)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (orderPoly (grid n) (model E).heavy Q (J.map Selector.test) k)=slice J k (fixedMean E P):=by
  let X:=asExperiment E
  let m:=model E
  let val (j : X.law.Ω) (L : List (Selector (R n))) :=eval (X.first j) (X.second j) (fixedOrder (grid n) m.heavy P (L.map Selector.test))
  have sv v : (∑j∈X.atoms,X.law.mass j*slice J v (val j))=slice J v (fixedMean E P):=interchange _ _ _ _
  constructor
  · unfold polyMean
    simp_rw [trunc_as_slices,truncatedSlices,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
    rw [←sv,Finset.mul_sum];apply Finset.sum_congr rfl;intro s _;ring
  · unfold polyMean
    apply Eq.trans _ (sv k)
    apply Finset.sum_congr rfl
    intro j _
    rw [order_as_slices]
    apply congrArg (fun y : ℚ=>X.law.mass j*y)
    apply congrArg (slice J k);funext L
    exact fixed_base_congr _ _ _ _ _ _ (same j) _

theorem free_kept_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (p : Site) (hp : p∈grid n)
    (S T : List Site) (h : History n (model E) S T) (b : Direction) : 0≤eval S T (freeKept (model E) n p b):=by
  let m:=model E
  have pos:=square_G_pos E w.first w.second p hp
  have lines:=line_nonnegative E w S T h p (m.dirs.filter (keepForced b)) (fun _ hd=>(List.mem_filter.mp hd).1)
  simp only [freeKept,eval_times,scalar_eval,eval_singleton_empty]
  split <;> simp_all only [zero_mul,one_mul,mul_zero] <;> positivity

theorem single_slices {c n} (E : Construction c n) (w : MomentPaperWindow E) (p : Site) (hp : p∈grid n)
    (b : Direction) (v : RootCondition) (k : ℕ) :
    let m:=model E;let J:=rootSelectors (R n) p b;let P:=singleBase m n p b v false
    polyMean E (singlePoly m n p b v k false)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (singlePoly m n p b v k true)=slice J k (fixedMean E P):=by
  intro m J P
  let X:=asExperiment E
  have slots : J.map Selector.test=remainingSlots p (keepForced b) m.dirs:=single_slots p b
  have h:=poly_slices E P (singleBase m n p b v true) J k (by
    dsimp only
    intro j
    have hist:=physical_history X m rfl E.support j
    change eval (X.first j) (X.second j) (times (freeAbs m n p b) (v.seed n b))=
      eval (X.first j) (X.second j) (times (freeKept m n p b) (v.seed n b))
    rw [eval_times,eval_times,free_abs hist,abs_of_nonneg (free_kept_nonnegative E w p hp _ _ hist b)])
  rw [slots] at h
  exact h

end
end NoFourCircle.ThirdLayer.MergedRootLines
