import NoFourOnACircleV3_3_HostUnforcedReadout
import NoFourOnACircleV3_3_HostOneRootInventory

/-! # Clean two-root and one-root trial tests in the fixed-order moments -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem frozen_clean_reads {c n host p q U V} (E : HostPopulation.Construction c n host) (k : Slots p q U V) (pk : key p k.val.1=k.val)
    (on : aligned (direction (R n) k.val.1) p q=true) (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val))
    (F : @Table (R n) n host p q U V) (reg : ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q)
    (clean : CleanDemands (demands n host p q U V F)) (safe : ¬charged (frozenTemplate k v) F) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) k.val.1) (List.finRange (inventory (R n)).length)++
      oneSelectors q (direction (R n) k.val.1) (List.finRange (inventory (R n)).length))) :
    let b:=direction (R n) k.val.1;let D:=indexes (R n) (keepForced b);let A:=tableAxes F p D++tableAxes F q D
    A.Nodup ∧ regularTestAxes F A T :=by
  intro b D A
  have ne : p≠q:=fun eq=>reg (Or.inl eq)
  obtain ⟨nd,rs,ord⟩:=frozen_original p q ne k.val.1 on T sub
  have kept (j) (hj:j∈D):= (List.mem_filter.mp hj).2
  exact unforced_conditions F b D D ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) (Or.inl ne)
    kept kept T rs (List.Nodup.of_map ticket nd) ord (frozen_unique E k pk on v F reg clean safe)

theorem single_clean_reads {c n host p U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U V) (clean : CleanDemands (demands n host p p U V F))
    (b : Direction) (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p b (List.finRange (inventory (R n)).length))) :
    let D:=indexes (R n) (keepForced b);let A:=tableAxes F p D
    A.Nodup ∧ regularTestAxes F A T :=by
  intro D A;obtain ⟨nd,mem⟩:=single_original p b T sub
  have fact:=unforced_conditions F b D [] ((List.nodup_finRange _).filter _) List.nodup_nil (Or.inr rfl)
    (fun j hj=>(List.mem_filter.mp hj).2) (fun _ h=>(List.not_mem_nil h).elim) T
    (fun s hs=>Or.inl (mem s hs).1) (List.Nodup.of_map ticket nd) (fun s hs=>(mem s hs).2) (one_root_unique E F clean)
  simpa only [tableAxes,List.flatMap_nil,List.append_nil] using fact

/-- Omitting one distinguished positive tag from the vacancy list deducts
its factor once. It remains valid when the other tag on the same line is
also present. -/
theorem single_old_vacancy {c n host p U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U V)
    (clean : CleanDemands (demands n host p p U V F)) (i : Index (R n)) (tag : Bool) (z : Site) (ne : z≠p)
    (same : hasSite tag (readLine F p i) z) (D : List (Index (R n))) (hasI : i∈D) (nd : D.Nodup) :
    policyProduct (HostTransfer.modelData E).model F p D (fun _=>none)=
      (1-(HostTransfer.modelData E).model.occupancy (ProbeGraph.axisOf p z))*policyProduct (HostTransfer.modelData E).model F p D (compulsory i tag) :=by
  let S:=taggedList p D (fun _=>none);let W:=taggedList p D (compulsory i tag)
  let Y:=ProbeGraph.axisOf p z;let f:Axis→ℚ:=fun a=>1-(HostTransfer.modelData E).model.occupancy a
  let t:Selector (R n):=⟨p,i,tag⟩
  have roots (s) (hs:s∈S) : s.root=p ∨s.root=p:=Or.inl ((tagged_mem ..).mp hs).1
  have rootsW (s) (hs:s∈W) : s.root=p ∨s.root=p:=Or.inl ((tagged_mem ..).mp hs).1
  have un:=one_root_unique E F clean
  have nS : (S.flatMap (selectedAxes F)).Nodup:=unique_list F un S (List.Nodup.of_map ticket (tags_ticket_nd p D _ nd)) roots
  have nW : (W.flatMap (selectedAxes F)).Nodup:=unique_list F un W (List.Nodup.of_map ticket (tags_ticket_nd p D _ nd)) rootsW
  have atT : Y∈selectedAxes F t:=List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨Option.mem_toList.mpr same,decide_eq_true ne⟩,rfl⟩
  have dropped : Y∉W.flatMap (selectedAxes F):=by
    intro h;obtain ⟨s,hs,ha⟩:=List.mem_flatMap.mp h
    obtain rfl:=un s t (rootsW s hs) (Or.inl rfl) Y ha atT
    have h:=((tagged_mem ..).mp hs).2.2;exact h (by simp [compulsory,t])
  have sameSet : (S.flatMap (selectedAxes F)).toFinset=insert Y (W.flatMap (selectedAxes F)).toFinset:=by
    ext a;simp only [List.mem_toFinset,Finset.mem_insert,List.mem_flatMap]
    constructor
    · rintro ⟨s,hs,hit⟩;obtain ⟨r,j,_⟩:=(tagged_mem ..).mp hs
      by_cases d:some s.label=compulsory i tag s.i
      · have si:s.i=i:=by by_contra no;simp [compulsory,no] at d
        have st:s.label=tag:=by simpa [compulsory,si] using d
        have eq:s=t:=by cases s;dsimp at r si st;subst_vars;rfl
        subst s;left;obtain ⟨w,_,tagged',eq⟩:=selected_point F t hit
        have wz:w=z:=Option.some.inj (tagged'.symm.trans same)
        exact eq.symm.trans (congrArg (ProbeGraph.axisOf p) wz)
      · exact Or.inr ⟨s,(tagged_mem ..).mpr ⟨r,j,d⟩,hit⟩
    · rintro (eq|⟨s,hs,hit⟩)
      · subst a;exact ⟨t,(tagged_mem ..).mpr ⟨rfl,hasI,by simp⟩,atT⟩
      · obtain ⟨r,j,_⟩:=(tagged_mem ..).mp hs;exact ⟨s,(tagged_mem ..).mpr ⟨r,j,by simp⟩,hit⟩
  have val : ((S.flatMap (selectedAxes F)).map f).prod=f Y*((W.flatMap (selectedAxes F)).map f).prod:=by
    rw [←List.prod_toFinset f nS,←List.prod_toFinset f nW,sameSet,Finset.prod_insert (by simpa using dropped)]
  rw [policy_product,policy_product,policy_list,policy_list];change _*((S.flatMap (selectedAxes F)).map f).prod=f Y*(_*((W.flatMap (selectedAxes F)).map f).prod)
  rw [val];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
