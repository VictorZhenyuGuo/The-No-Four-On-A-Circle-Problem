import NoFourOnACircleV3_2_RootPairTransfer
import NoFourOnACircleV3_2_FrozenRecordExcess

/-! # The frozen-line polynomial with both true root-absence gates -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def candidateHook {r n p q U V} (x : Site) (hx : x∈grid n) (i : Index r)
    (on : key x i∈merged p q U V) : Hook n p q U V :=
  ⟨x,x,i,on,hx,by simp [aligned]⟩

def candidateFactor {r n p q U V} (h : @Hook r n p q U V) (m : Model) (F : Table n p q U V) :=
  (2*m.G h.root)⁻¹*(if isOld h F then 0 else 1)

theorem free_kept_table {c n p q U V} (E : Construction c n) (x : Site) (pg : x∈grid n) (i : Index (R n))
    (on : key x i∈merged p q U V) (b : Direction)
    (base : ∀j∈indexes (R n) (keepForced b),key x j∈merged p q U V) (o : E.population.Ω) :
    let m:=model E;let M:=asExperiment E;let h:= candidateHook x pg i on;let F:=physicalTable E p q U V o
    let J:=indexes (R n) (keepForced b)
    eval (M.first o) (M.second o) (freeKept m n x b)=(candidateFactor h m F*lineResponse m F x J)*
      ((tableAxes F x J).map (vacancy (heavyB (R n)) (M.first o) (M.second o))).prod := by
  intro m M h F J
  have eq:=observed_line_product E m rfl p q x U V J base o
  have dirsEq:=index_directions (R n) (keepForced b)
  change J.map (direction (R n))=m.dirs.filter (keepForced b) at dirsEq
  rw [dirsEq] at eq
  rw [freeKept,eval_times,eval_times,scalar_eval,eval_singleton_empty,eq]
  unfold candidateFactor
  rw [observed_old E h o]
  by_cases old:x∈(asExperiment E).first o++(asExperiment E).second o <;>
    simp only [h,candidateHook,M,F,old,if_true,if_false,mul_assoc]


theorem site_record_injective {L : Finset GridPoint} : Function.Injective (siteRecord (L:=L)) :=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  have inj (x y : L) (h : loc x.val=loc y.val) : x=y:=Subtype.ext (congrArg point h)
  cases a <;> cases b <;> cases c <;> cases d <;> simp [siteRecord] <;> aesop

/-- All candidate checks and every query axis use the same sampled table;
the complete frozen-line condition is charged once. -/
theorem frozen_pair_physical {c n p q U V} (E : Construction c n) (pg : p∈grid n) (qg : q∈grid n)
    (i : Index (R n)) (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)), key p j∈merged p q U V)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) i)),key q j∈merged p q U V)
    (pi : key p i∈merged p q U V) (qi : key q i∈merged p q U V)
    (v : Option (carrier n p q U (key p i))×Option (carrier n p q U (key p i)))
    (support : supportedRecord ((grid n).filter (fun z=>aligned (direction (R n) i) p z=true)) (siteRecord v))
    (T : List (Selector (R n))) (covered : ∀s∈T,key s.root s.i∈merged p q U V) :
    let b:=direction (R n) i;let D:=indexes (R n) (keepForced b);let m:=model E;let M:=asExperiment E
    let h:=candidateHook p pg i pi;let t:=candidateHook q qg i qi
    let w (F : Table n p q U V):=candidateFactor h m F*lineResponse m F p D*(candidateFactor t m F*lineResponse m F q D)
    let k : Slots p q U V:=⟨key p i,pi⟩
    let A:=(fun F : Table n p q U V=>tableAxes F p D++tableAxes F q D)
    (∑o∈M.atoms,M.law.mass o*eval (M.first o) (M.second o) (fixedOrder (grid n) m.heavy
      (frozenBase n b p (siteRecord v) (freeKept m n p b) (freeKept m n q b)) (T.map Selector.test)))=
      ∑F∈Finset.univ.filter (fun F : Table n p q U V=>F k=v),w F*signedLeaves F (recordVacancy E (demands n p q U V F)) T (A F) :=by
  intro b D m M h t w k A
  let value (F : Table n p q U V):=if F k=v then w F else 0
  have integral:=gated_tests_integral E m rfl p q U V T covered value A
  have restricted : (∑F,value F*signedLeaves F (recordVacancy E (demands n p q U V F)) T (A F))=
    ∑F∈Finset.univ.filter (fun F : Table n p q U V=>F k=v),w F*signedLeaves F (recordVacancy E (demands n p q U V F)) T (A F):=by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro F _;by_cases on:F k=v <;> simp [on,value]
  rw [←restricted,←integral]
  apply Finset.sum_congr rfl;intro o _
  let F:=physicalTable E p q U V o
  have hist:=physical_history M m rfl E.support o
  have bi : b∈m.dirs:=List.get_mem ..
  have obs : siteRecord (F k)=actualRecord b p (M.first o) (M.second o):=observed_table_record E p q p U V i pi o
  have event : actualRecord b p (M.first o) (M.second o)=siteRecord v ↔ F k=v:=by rw [←obs];exact site_record_injective.eq_iff
  rw [eval_fixed _ _ _ _ hist.first hist.second hist.axes,frozenBase,eval_times,eval_times,
    eval_record _ _ _ b p hist.first hist.second (hist.line₁ p b bi) (hist.line₂ p b bi) _ support,
    free_kept_table E p pg i pi b left o,free_kept_table E q qg i qi b right o]
  have actual : physicalTable E p q U V o=F:=rfl
  simp only [actual,value,A,List.map_append,List.prod_append,List.map_map,Function.comp_def]
  by_cases on:F k=v
  · rw [if_pos (event.mpr on),if_pos on];dsimp only [w,h,t,D,M,F];ring
  · rw [if_neg (fun eq=>on (event.mp eq)),if_neg on];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
