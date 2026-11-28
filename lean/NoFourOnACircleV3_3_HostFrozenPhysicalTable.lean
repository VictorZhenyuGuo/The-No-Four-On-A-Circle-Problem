import NoFourOnACircleV3_3_HostRootPairTransfer
import NoFourOnACircleV3_3_HostFrozenRecordExcess

/-! # The frozen-line polynomial with both true root-absence gates -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def candidateHook {r n host p q U V} (x : Site) (hx : x∈grid n) (xh : point x∈host) (i : Index r)
    (on : key x i∈merged p q U V) : Hook n host p q U V :=
  ⟨x,x,i,on,hx,xh,by simp [aligned]⟩

def candidateFactor {r n host p q U V} (h : @Hook r n host p q U V) (m : Model) (F : Table n host p q U V) :=
  (2*m.G h.root)⁻¹*(if isOld h F then 0 else 1)

theorem free_kept_table {c n host p q U V} (E : HostPopulation.Construction c n host) (x : Site) (pg : x∈grid n) (ph : point x∈host) (i : Index (R n))
    (on : key x i∈merged p q U V) (b : Direction)
    (base : ∀j∈indexes (R n) (keepForced b),key x j∈merged p q U V) (o : E.population.Ω) :
    let m:=(HostTransfer.modelData E).model;let h:= candidateHook x pg ph i on;let F:=physicalTable E p q U V o
    let J:=indexes (R n) (keepForced b)
    eval (HostTransfer.first E o) (HostTransfer.second E o) (freeKept m n x b)=(candidateFactor h m F*lineResponse m F x J)*
      ((tableAxes F x J).map (vacancy (heavyB (R n)) (HostTransfer.first E o) (HostTransfer.second E o))).prod := by
  intro m h F J
  have eq:=observed_line_product E m rfl p q x U V J base o
  have dirsEq:=index_directions (R n) (keepForced b)
  change J.map (direction (R n))=m.dirs.filter (keepForced b) at dirsEq
  rw [dirsEq] at eq
  rw [freeKept,eval_times,eval_times,scalar_eval,eval_singleton_empty,eq]
  unfold candidateFactor
  rw [observed_old E h o]
  by_cases old:x∈HostTransfer.first E o++HostTransfer.second E o <;>
    simp only [h,candidateHook,F,old,if_true,if_false,mul_assoc]


theorem site_record_injective {L : Finset GridPoint} : Function.Injective (siteRecord (L:=L)) :=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  have inj (x y : L) (h : loc x.val=loc y.val) : x=y:=Subtype.ext (congrArg point h)
  cases a <;> cases b <;> cases c <;> cases d <;> simp [siteRecord] <;> aesop

/-- All candidate checks and every query axis use the same sampled table;
the complete frozen-line condition is charged once. -/
theorem frozen_pair_physical {c n host p q U V} (E : HostPopulation.Construction c n host) (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host)
    (i : Index (R n)) (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)), key p j∈merged p q U V)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) i)),key q j∈merged p q U V)
    (pi : key p i∈merged p q U V) (qi : key q i∈merged p q U V)
    (v : Option (carrier n host p q U (key p i))×Option (carrier n host p q U (key p i)))
    (support : supportedRecord ((grid n).filter (fun z=>aligned (direction (R n) i) p z=true)) (siteRecord v))
    (T : List (Selector (R n))) (covered : ∀s∈T,key s.root s.i∈merged p q U V) :
    let b:=direction (R n) i;let D:=indexes (R n) (keepForced b);let m:=(HostTransfer.modelData E).model
    let h:=candidateHook p pg ph i pi;let t:=candidateHook q qg qh i qi
    let w (F : Table n host p q U V):=candidateFactor h m F*lineResponse m F p D*(candidateFactor t m F*lineResponse m F q D)
    let k : Slots p q U V:=⟨key p i,pi⟩
    let A:=(fun F : Table n host p q U V=>tableAxes F p D++tableAxes F q D)
    (∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o) (fixedOrder (grid n) m.heavy
      (frozenBase n b p (siteRecord v) (freeKept m n p b) (freeKept m n q b)) (T.map MergedRootLines.Selector.test)))=
      ∑F∈Finset.univ.filter (fun F : Table n host p q U V=>F k=v),w F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F) :=by
  intro b D m h t w k A
  let value (F : Table n host p q U V):=if F k=v then w F else 0
  have integral:=gated_tests_integral E m rfl p q U V T covered value A
  have restricted : (∑F,value F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F))=
    ∑F∈Finset.univ.filter (fun F : Table n host p q U V=>F k=v),w F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F):=by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro F _;by_cases on:F k=v <;> simp [on,value]
  rw [←restricted,←integral]
  apply Finset.sum_congr rfl;intro o _
  let F:=physicalTable E p q U V o
  have hist:=HostTransfer.physical_history E m rfl o
  have bi : b∈m.dirs:=List.get_mem ..
  have obs : siteRecord (F k)=actualRecord b p (HostTransfer.first E o) (HostTransfer.second E o):=observed_table_record E p q p U V i pi o
  have event : actualRecord b p (HostTransfer.first E o) (HostTransfer.second E o)=siteRecord v ↔ F k=v:=by rw [←obs];exact site_record_injective.eq_iff
  rw [eval_fixed _ _ _ _ hist.first hist.second hist.axes,frozenBase,eval_times,eval_times,
    eval_record _ _ _ b p hist.first hist.second (hist.line₁ p b bi) (hist.line₂ p b bi) _ support,
    free_kept_table E p pg ph i pi b left o,free_kept_table E q qg qh i qi b right o]
  have actual : physicalTable E p q U V o=F:=rfl
  simp only [actual,value,A,List.map_append,List.prod_append,List.map_map,Function.comp_def]
  by_cases on:F k=v
  · rw [if_pos (event.mpr on),if_pos on];dsimp only [w,h,t,D,F];ring
  · rw [if_neg (fun eq=>on (event.mp eq)),if_neg on];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
