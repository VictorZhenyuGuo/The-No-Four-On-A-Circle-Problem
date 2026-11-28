import NoFourOnACircleV3_3_HostOrdinaryTableGates
import NoFourOnACircleV3_3_HostCrossingRecords
import NoFourOnACircleV3_3_HostSpread

/-! # Exceptional positive records averaged over the full physical table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder JointPattern
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

/-- All marks of the observed joint record, independent of which root
or selector reads them, are genuine old points of this realization. -/
theorem positive_marks_observed {c n host} (E : HostPopulation.Construction c n host) (p q : Site) (U V : Finset (Index (R n))) (j : E.population.Ω) :
    desired (demands n host p q U V (physicalTable E p q U V j))⊆HostTransfer.oldUnion E j := by
  intro x hx
  obtain ⟨i,y,hy,rfl⟩:=(needed_iff _ _ _).mp hx
  let F:=physicalTable E p q U V j
  have h:=HostFrozenLine.observed_hits E (point (direction (R n) i.val.1)) (point (pivot p q U i.val)) (demands_heavy n host p q U V F i) j
  change y∈points (F i).1++points (F i).2 at hy
  rcases List.mem_append.mp hy with l|r
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp l
    have eq : (F i).1=some z:=Option.mem_toList.mp hz
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=loc) ((h z).1.mp eq)))
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp r
    have eq : (F i).2=some z:=Option.mem_toList.mp hz
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=loc) ((h z).2.mp eq)))

private theorem prod_gate {ι : Type*} (xs : List ι) (f : ι→ℚ) (gate : ∀i∈xs,f i=0 ∨ f i=1) :
    (xs.map f).prod=0 ∨ (xs.map f).prod=1 := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    cases gate x List.mem_cons_self with
    | inl hit=>simp [hit]
    | inr hit=>simpa [hit] using ih (fun i hi=>gate i (List.mem_cons_of_mem _ hi))

private theorem observed_witness {Ω F S : Type*} [DecidableEq S] [DecidableEq F] (O : Finset Ω) (μ : Ω→ℚ)
    (non : ∀o,0≤μ o) (M : Ω→Finset S) (pick : Ω→F) (bad : Finset F) (g : F→ℚ)
    (v b : Ω→ℚ) (vp : ∀o,v o=0 ∨ v o=1) (bp : ∀o,b o=0 ∨ b o=1)
    (K : ℚ) (kp : 0≤K) (cap : ∀F∈bad,|g F|≤K) (fixed : Finset S) (W : Finset (Finset S))
    (hit : ∀o,pick o∈bad→g (pick o)≠0→∃w∈W,fixed∪w⊆M o) :
    |∑o∈O,μ o*(if pick o∈bad then g (pick o) else 0)*v o*b o|≤K*∑w∈W,marginal O μ M (fixed∪w) := by
  have term o :
      |(if pick o∈bad then g (pick o) else 0)*v o*b o|≤K*∑w∈W,event (M o) (fixed∪w) := by
    have en (w : Finset S) : 0≤event (M o) (fixed∪w):=by unfold event;split <;> norm_num
    have rb:=mul_nonneg kp (Finset.sum_nonneg (s:=W) (fun w _=>en w))
    by_cases active : pick o∈bad
    · by_cases nz : g (pick o)=0
      · simpa only [if_pos active,nz,zero_mul,abs_zero] using rb
      · obtain ⟨w,hw,sub⟩:=hit o active nz
        have pos:=Finset.single_le_sum (s:=W) (f:=fun w=>event (M o) (fixed∪w)) (fun x _=>en x) hw
        have hitW : event (M o) (fixed∪w)=1:=if_pos sub
        change event (M o) (fixed∪w)≤_ at pos
        rw [hitW] at pos
        have top:=(cap _ active).trans (le_mul_of_one_le_right kp pos)
        rw [if_pos active]
        rcases vp o with x|x <;> rcases bp o with y|y <;> simp only [x,y,mul_zero,abs_zero,mul_one] <;> assumption
    · simpa only [if_neg active,zero_mul,abs_zero] using rb
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑o∈O,μ o*(K*∑w∈W,event (M o) (fixed∪w)) := by
      apply Finset.sum_le_sum;intro o _
      simpa only [mul_assoc,abs_mul,abs_of_nonneg (non o)] using mul_le_mul_of_nonneg_left (term o) (non o)
    _ = _ := by
      unfold marginal
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro w _;apply Finset.sum_congr rfl;intro o _;ring

private theorem unlabelled_set {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (Z : Finset Site)
    (ord : Z.card≤(B n)^10001) :
    marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) Z≤4*(2*SecondGraph.W E.H/(n:ℚ))^Z.card := by
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ml : 0≤E.μ := by unfold HostPopulation.Construction.α at α;exact nonneg_of_mul_nonneg_right α.1 (by exact_mod_cast E.positive : (0:ℚ)<n)
  have nm : (n:ℚ)*E.μ≤1 := α.2
  exact HostTransfer.old_union_spread E ml nm hs Z ord ord

/-- Positive-record exceptions are averaged before an absent slot is
expanded. All ordinary obstruction and geometric vacancy indicators
are retained in this sub-sum. There is no factor exponential in the
number of inspected lines or in the number of selectors. -/
theorem positive_table_witness {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (p q : Site) (U V : Finset (Index (R n))) (T : List (Selector (R n)))
    (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (bad : Finset (Table n host p q U V)) (g : Table n host p q U V→ℚ) (A : Table n host p q U V→List Axis)
    (K : ℚ) (kp : 0≤K) (bound : ∀F∈bad,|g F|≤K)
    (fixed : Finset Site) (Wit : Finset (Finset Site))
    (hit : ∀F∈bad,g F≠0→∃w∈Wit,fixed∪w⊆desired (demands n host p q U V F))
    (α : 0≤E.α ∧ E.α≤1) (ord : ∀w∈Wit,(fixed∪w).card≤(B n)^10001) :
    |∑F∈bad,g F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F)|≤
      K*∑w∈Wit,4*(2*SecondGraph.W E.H/(n:ℚ))^(fixed∪w).card := by
  let pick:=physicalTable E p q U V
  let mask (F : Table n host p q U V):=if F∈bad then g F else 0
  let v (o : E.population.Ω) := ((A (pick o)).map (vacancy (heavyB (R n)) (HostTransfer.first E o) (HostTransfer.second E o))).prod
  let b (o : E.population.Ω) := (T.map (fun s=>obstruction (grid n) m.heavy (HostTransfer.first E o) (HostTransfer.second E o) s.test)).prod
  have ve o : v o=0 ∨ v o=1 := prod_gate _ _ (fun a _=>by unfold vacancy;split <;> simp)
  have be o : b o=0 ∨ b o=1 := by
    apply prod_gate
    intro s _
    have dir : direction (R n) s.i∈m.dirs:=dm ▸List.get_mem ..
    have hist:=HostTransfer.physical_history E m dm o
    apply obstruction_zero_or_one
    · cases h:s.label <;> simp only [MergedRootLines.Selector.test,h,Bool.false_eq_true,ite_false,ite_true] <;> first | exact hist.first | exact hist.second
    · cases h:s.label <;> simp only [MergedRootLines.Selector.test,h,Bool.false_eq_true,ite_false,ite_true] <;> first | exact hist.line₁ _ _ dir | exact hist.line₂ _ _ dir
  have phys:=gated_tests_integral E m dm p q U V T covered mask A
  change (∑o∈(HostTransfer.atoms E),E.population.mass o*mask (pick o)*v o*b o)=_ at phys
  have masked : (∑F,g F*(if F∈bad then (signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F)) else 0))=
      ∑F∈bad,g F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F) :=by
    simp_rw [mul_ite,mul_zero];simp
  have eq : (∑o∈(HostTransfer.atoms E),E.population.mass o*mask (pick o)*v o*b o)=
      ∑F∈bad,g F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F) := by
    rw [phys,←masked];apply Finset.sum_congr rfl;intro F _;by_cases hf:F∈bad <;> simp [mask,hf]
  rw [←eq]
  have detect (o : E.population.Ω) (hF : pick o∈bad) (act : g (pick o)≠0) :
      ∃w∈Wit,fixed∪w⊆HostTransfer.oldUnion E o :=by
    obtain ⟨w,hw,sub⟩:=hit (pick o) hF act
    exact ⟨w,hw,sub.trans (positive_marks_observed E p q U V o)⟩
  have proj:=@observed_witness E.population.Ω (Table n host p q U V) Site _ _ (HostTransfer.atoms E) E.population.mass E.population.nonneg
    (HostTransfer.oldUnion E) pick bad g v b ve be K kp bound fixed Wit detect
  have coarse : (∑w∈Wit,marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) (fixed∪w))≤
      ∑w∈Wit,4*(2*SecondGraph.W E.H/(n:ℚ))^(fixed∪w).card := by
    apply Finset.sum_le_sum;intro w hw
    exact unlabelled_set E α (fixed∪w) (ord w hw)
  exact proj.trans (mul_le_mul_of_nonneg_left coarse kp)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
