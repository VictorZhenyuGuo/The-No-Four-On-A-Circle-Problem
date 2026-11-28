import NoFourOnACircleV3_3_HostRegularPlanTable

/-! # Removing the partner labels on each regular independent table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem plan_zero {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e)
    (t : Forced n host e.1 f.1 U V f) (reg : ¬Exceptional (inventory (R n)).toFinset e f)
    (b : Direction) (T : List (Selector (R n))) (x y : Bool) (F : Table n host e.1 f.1 U V)
    (absent : ¬(tagged h.partner F x ∧tagged t.partner F y)) : planPay E h t b T x y F=0 :=by
  have roles:=forced_roles h t (distinct_root_forcings h t reg) b T x y
  unfold planPay
  by_cases left:tagged h.partner F x
  · have miss : ¬tagged t.partner F y:=fun z=>absent ⟨left,z⟩
    apply Finset.prod_eq_zero (Finset.mem_univ t.slot)
    rw [roles.2,trialPay,if_neg];cases y <;> exact miss
  · apply Finset.prod_eq_zero (Finset.mem_univ h.slot)
    rw [roles.1,trialPay,if_neg];cases x <;> exact left

def goodRead {r n host e f U V} (h : @Forced r n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f)
    (F : Table n host e.1 f.1 U V) (D : List (Index r)) (T : List (Selector r)) :=
    ¬isOld h.candidate F ∧ ¬isOld t.candidate F ∧
    (∀x y,tagged h.partner F x→tagged h.partner F y→x=y) ∧
    (∀x y,tagged t.partner F x→tagged t.partner F y→x=y) ∧
    ∀x y,tagged h.partner F x→tagged t.partner F y→
    let Q:=policyAxes F e.1 D (compulsory h.i x)++policyAxes F f.1 D (compulsory t.i y)
    Q.Nodup ∧ ProbeGraph.axisOf e.1 e.2∉Q ∧
    regularTestAxes F (tableAxes F e.1 D++tableAxes F f.1 D) T

/-- A missing compulsory point contributes zero for every colour branch.
When both occur, exactly one branch is supported and its shared-vacancy
factor converts the physical readout to the product trial. -/
theorem unlabelled_table {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host e.1 f.1 U V e)
    (t : @Forced (R n) n host e.1 f.1 U V f) (F : @Table (R n) n host e.1 f.1 U V) (T : List (Selector (R n)))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (ne : e.2≠e.1) (nf : f.2≠f.1) (same : ProbeGraph.axisOf f.1 f.2=ProbeGraph.axisOf e.1 e.2)
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈U)
    (right : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈V)
    (members : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i;let D:=indexes (R n) (keepForced b);let m:=(HostTransfer.modelData E).model
    (isOld h.partner F → isOld t.partner F → goodRead h t F D T) →
    (h.prefactor m F*t.prefactor m F)*(lineResponse m F e.1 D*lineResponse m F f.1 D)*
      signedLeaves F (modelVacancies E) T (tableAxes F e.1 D++tableAxes F f.1 D)=
    (1-m.occupancy (ProbeGraph.axisOf e.1 e.2))*rootNorm m e f*
      ∑x : Bool,∑y : Bool,planPay E h t b T x y F :=by
  intro b D m good
  have occurs (g : Hook n host e.1 f.1 U V) : isOld g F ↔ ∃z : Bool,tagged g F z:=by
    unfold isOld;simp only [Bool.exists_bool]
  by_cases both:isOld h.partner F ∧ isOld t.partner F
  · obtain ⟨an,bn,uniq,uniq',geo⟩:=good both.1 both.2
    obtain ⟨x,hx⟩:=(occurs _).mp both.1;obtain ⟨y,hy⟩:=(occurs _).mp both.2
    have hi : h.i∈D:=by simp [D,indexes,b,keepForced]
    have tj : t.i∈D:=common ▸ hi
    obtain ⟨nd,fresh,regT⟩:=geo x y hx hy
    have one:=full_regular_leaf E h t F x y hx hy ne nf same D D hi tj T nd fresh regT
    have pin:=pinned_plan E h t F x y T reg common hx hy sub left right members
    have term : (∑z : Bool,∑v : Bool,planPay E h t b T z v F)=planPay E h t b T x y F :=by
      rw [Finset.sum_eq_single x,Finset.sum_eq_single y]
      · intro j _ diff;apply plan_zero E h t reg;intro hits;exact diff (uniq' j y hits.2 hy)
      · exact fun no=>(no (Finset.mem_univ _)).elim
      · intro i _ diff;apply Finset.sum_eq_zero;intro j _;apply plan_zero E h t reg
        intro hits;exact diff (uniq i x hits.1 hx)
      · exact fun no=>(no (Finset.mem_univ _)).elim
    have base : h.prefactor m F*t.prefactor m F=rootNorm m e f :=by
      simp [Forced.prefactor,both.1,both.2,an,bn,rootNorm]
    rw [base,mul_assoc,one,term,pin];ring
  · have zero : ∀x y,planPay E h t b T x y F=0:=by
      intro x y;apply plan_zero E h t reg;intro z;exact both ⟨(occurs _).mpr ⟨_,z.1⟩,(occurs _).mpr ⟨_,z.2⟩⟩
    have failed : h.prefactor m F*t.prefactor m F=0:=by
      rcases not_and_or.mp both with miss|miss <;> simp [Forced.prefactor,miss]
    simp [failed,zero]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
