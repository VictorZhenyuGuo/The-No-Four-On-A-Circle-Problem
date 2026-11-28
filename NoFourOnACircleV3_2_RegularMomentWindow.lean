import NoFourOnACircleV3_2_RecordWindow
import NoFourOnACircleV3_2_GatedRecordCost
import NoFourOnACircleV3_2_FreeQueryAxes

/-! # Comparison on the manuscript's square, after extracting the irregular records -/
namespace NoFourCircle.FrozenLine
open Filter ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer TwoColourPopulation
open RootTestGeometry FirstSource FirstDirections PaperScale SecondGraph RegularDensity MomentVacancy BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def freeEntries {ι : Type*} [Fintype ι] {n : ℕ} (r : ι→Demand n) (A : Finset Axis) :=
  Finset.univ.filter fun u : ∀i,Entry (r i) => regular r u ∧ freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList

def regularWindowLaw {c n} (E : Construction c n) :=
  ∀{ι : Type} [Fintype ι] (r : ι→Demand n), (∀i,(r i).d∈dirs (R n)) →
    ∀(slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (A : Finset Axis),
    (∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a)) →
    2*Fintype.card ι + 2*A.card ≤68+3*truncationOrder n →
    let bad:=Finset.univ\freeEntries r A
    let normal:=fun a=>point (direction (R n) (slot a))
    let ref:=refVacancies E normal A
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*ref|:ℚ):ℝ) ≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^prescribed r +
      ((|∑u∈bad,coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A|:ℚ):ℝ)+
      ((|∑u∈bad,coefficient r u*referenceEntry E r u*ref|:ℚ):ℝ)

/-- Simultaneous in every complete record and finite family of distinct
heavy axes. The only uncontrolled terms are written out as two sums over
the explicitly defined complement of the free regular choices. -/
theorem paper_regular_window : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ E : Construction c n,PatternLaw E ∧ regularWindowLaw E := by
  obtain ⟨c,cp,rates⟩:=record_window
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [paper_marked_parameters cp,rates,lg.eventually_ge_atTop 10000000] with n pop window huge
  obtain ⟨E,law,_,ai,bi,small⟩:=pop
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at huge
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [huge]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  refine ⟨E,law,?_⟩
  intro ι ty r hd slot off A axes dim
  let m:=Fintype.card ι
  let q:=A.card
  let F:=freeEntries r A
  let normal:=fun a=>point (direction (R n) (slot a))
  have pass u (hu : u∈F) :
      ((|vacancyMass E (oldMarks r u) (newMarks r u) A-referenceEntry E r u*refVacancies E normal A|:ℚ):ℝ)≤entryError E r u A := by
    obtain ⟨reg,free⟩:= (Finset.mem_filter.mp hu).2
    let I:=oldMarks r u
    let Q:=newMarks r u
    have ar : I.length+Q.length=arity r u := by simp [I,Q,oldMarks,newMarks,arity]
    have le:=entry_arity r u
    have dim' : arity r u+2*A.card≤R n := (by omega : arity r u+2*A.card≤68+3*truncationOrder n).trans window.1
    have limit : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001 := by
      have card := (Finset.card_union_le I.toFinset Q.toFinset).trans (Nat.add_le_add (List.toFinset_card_le I) (List.toFinset_card_le Q))
      have rk:=E.window.rank
      have rp:=E.window.positiveR
      have h : R n+4≤B n :=by nlinarith [Nat.one_le_pow 2 (R n) rp]
      exact (by omega : (I.toFinset∪Q.toFinset).card+4≤B n).trans (Nat.le_self_pow (by decide : 10001≠0) _)
    have restore (X : List GridPoint) : (X.map loc).map point=X := by simp [List.map_map,show point ∘ loc=id from rfl]
    have ok : PaperCompatible n (R n) (markSet I) (markSet Q) := by
      unfold markSet I Q oldMarks newMarks
      rw [restore,restore]
      exact reg.2.2.1
    exact vacancy_entry E law ai bi r hd u reg slot off A axes free dim' small limit (clean_of_free I Q ok A free)
  have cmp:=gated_record_cost E r hd A normal F ai bi hh pass
  dsimp only at cmp ⊢
  have pay:=window.2 E.H (2*m+2*q) m q hh E.bandwidth.2 dim (by dsimp only [m,q] at *;omega)
  have nn : 0≤(n:ℝ)^prescribed r:=by positivity
  apply cmp.trans
  apply add_le_add (add_le_add _ le_rfl) le_rfl
  apply le_trans _ (div_le_div_of_nonneg_right pay nn)
  exact (by ring_nf : (3*2^q*envelope n E.H (2*m+2*q))*((4:ℝ)^m/(n:ℝ)^prescribed r) =
    (3*2^q*4^m*envelope n E.H (2*m+2*q))/(n:ℝ)^prescribed r).le

end
end NoFourCircle.FrozenLine
