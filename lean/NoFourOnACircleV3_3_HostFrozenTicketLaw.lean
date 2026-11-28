import NoFourOnACircleV3_3_HostPaperTrialConditions
import NoFourOnACircleV3_3_HostFrozenRecordExcess

/-! # Distinct real trial occurrences for a common frozen line, including its shared label slots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1300000

theorem key_at_point {r n host p q U V} (k : @Slots r p q U V) (x : GridPoint) (hx : x∈carrier n host p q U k.val) :
    key (loc x) k.val.1=k.val :=
  MergedRootLines.key_at_point k x (Geometry.point ⟨x,hx⟩).prop

def UniqueTests {r n host p q U V} (F : @Table r n host p q U V) :=
  ∀s t : Selector r,(s.root=p ∨s.root=q)→(t.root=p ∨t.root=q)→∀a∈selectedAxes F s,a∈selectedAxes F t→s=t

private theorem recover_selector {r} {s t : Selector r} (rEq : s.root=t.root) (iEq : s.i=t.i) (tag : s.label=t.label) : s=t:=by
  cases s;cases t;simp_all

theorem one_root_unique {c n host p U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U V) (clean : CleanDemands (demands n host p p U V F)) :
    UniqueTests F :=by
  have geo : regular (demands n host p p U V F) F:=by by_contra bad;exact clean.positiveMarks (irregular_witness (demands n host p p U V F) (prescribedEntry (demands n host p p U V F)) E.window.positiveR bad)
  intro s t sr tr a sa ta
  have root : s.root=t.root:=(sr.elim id id).trans (tr.elim id id).symm
  obtain ⟨z,nz,sz,ez⟩:=selected_point F s sa;obtain ⟨w,_,tw,ew⟩:=selected_point F t ta
  rw [←root] at tw ew
  have fact:=same_root_trials E F F s.root z w s.i t.i s.label t.label nz sz tw (ez.trans ew.symm)
  exact recover_selector root fact.2.1 (fact.2.2.resolve_right (not_not_intro geo))

theorem frozen_mark_values {n host d p} (v : Option (line n host d p)×Option (line n host d p)) :
    frozenMarks (siteRecord v)=((points v.1++points v.2).map loc).toFinset :=by
  obtain ⟨x,y⟩:=v;cases x <;> cases y <;> simp [frozenMarks,siteRecord,points,unpackRecord,Finset.pair_comm]

theorem fixed_mark_set {r n host p q U V} (k : @Slots r p q U V) (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) :
    desired (demands n host p q U V (frozenTemplate k v))⊆frozenMarks (siteRecord v) :=by
  intro z hz;obtain ⟨j,w,hw,rfl⟩:=(needed_iff ..).mp hz
  change w∈points ((frozenTemplate k v j).1)++points ((frozenTemplate k v j).2) at hw
  by_cases same:j=k
  · subst j
    apply (frozen_mark_values v) ▸ List.mem_toFinset.mpr _
    apply List.mem_map.mpr;exact ⟨w,by simpa [frozenTemplate] using hw,rfl⟩
  · simp [points,frozenTemplate,same] at hw

theorem frozen_unique {c n host p q U V} (E : HostPopulation.Construction c n host) (k : Slots p q U V) (keyP : key p k.val.1=k.val)
    (on : aligned (direction (R n) k.val.1) p q=true)
    (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) (F : @Table (R n) n host p q U V)
    (reg : ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q) (clean : CleanDemands (demands n host p q U V F))
    (safe : ¬charged (frozenTemplate k v) F) : UniqueTests F :=by
  let M:=frozenMarks (siteRecord v)
  have along (u) (hu : u∈M) : aligned (direction (R n) k.val.1) p u=true:=by
    change u∈frozenMarks (siteRecord v) at hu
    rw [frozen_mark_values] at hu
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
    have support : w∈carrier n host p q U k.val:=by
      rcases List.mem_append.mp hw with member|member <;> obtain ⟨z,_,rfl⟩:=List.mem_map.mp member <;> exact z.prop
    exact (intercept_iff ..).mp (congrArg Prod.snd (keyP.trans (key_at_point k w support).symm))
  have geo : regular (demands n host p q U V F) F:=by by_contra bad;exact clean.positiveMarks (irregular_witness (demands n host p q U V F) (prescribedEntry (demands n host p q U V F)) E.window.positiveR bad)
  intro s t sr tr a sa ta
  obtain ⟨z,nz,sz,ez⟩:=selected_point F s sa;obtain ⟨w,_,tw,ew⟩:=selected_point F t ta
  have ax:=ez.trans ew.symm
  by_cases same:s.root=t.root
  · rw [←same] at tw ax
    have fact:=same_root_trials E F F s.root z w s.i t.i s.label t.label nz sz tw ax
    exact recover_selector same fact.2.1 (fact.2.2.resolve_right (not_not_intro geo))
  have payment (s t : Selector (R n)) (z w : Site) (sroot:s.root=p) (troot:t.root=q)
      (sz:hasSite s.label (readLine F s.root s.i) z) (tw:hasSite t.label (readLine F t.root t.i) w)
      (ax:ProbeGraph.axisOf s.root z=ProbeGraph.axisOf t.root w) : False:=by
    rw [sroot] at sz ax;rw [troot] at tw ax
    exact safe (cross_frozen_line (frozenTemplate k v) F M k.val.1 on along reg (fixed_mark_set k v) z w ⟨_,by simpa only [ambient_read] using hasSite_mem sz⟩ ⟨_,by simpa only [ambient_read] using hasSite_mem tw⟩ ax)
  exfalso
  rcases sr with sp|sq <;> rcases tr with tp|tq
  · exact same (sp.trans tp.symm)
  · exact payment s t z w sp tq sz tw ax
  · exact payment t s w z tp sq tw sz ax.symm
  · exact same (sq.trans tq.symm)

theorem unique_list {r n host p q U V} (F : @Table r n host p q U V) (uniq : UniqueTests F)
    (S : List (Selector r)) (nd : S.Nodup) (roots : ∀s∈S,s.root=p ∨s.root=q) :
    (S.flatMap (selectedAxes F)).Nodup:=by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s _;have cap:=selected_length F s
    cases eq:selectedAxes F s with
    | nil=>simp
    | cons a T=>rw [eq,List.length_cons] at cap;obtain rfl:T=[]:=List.length_eq_zero_iff.mp (by omega);simp
  · apply nd.pairwise_of_forall_ne;intro s hs t ht diff a old recent;exact diff (uniq s t (roots s hs) (roots t ht) a old recent)

theorem regular_unique_tests {r n host p q U V} (F : @Table r n host p q U V) (uniq : UniqueTests F) (B T : List (Selector r))
    (rB : ∀s∈B,s.root=p ∨s.root=q) (rT : ∀s∈T,s.root=p ∨s.root=q) (dis : B.Disjoint T) (nd : T.Nodup) :
    regularTestAxes F (B.flatMap (selectedAxes F)) T :=by
  constructor
  · intro s hs;apply Finset.disjoint_left.mpr;intro a h g
    obtain ⟨t,ht,ta⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact dis ht ((uniq t s (rB t ht) (rT s hs) a ta (List.mem_toFinset.mp g)).symm ▸hs)
  · apply nd.pairwise_of_forall_ne
    intro s hs t ht st;apply Finset.disjoint_left.mpr;intro a h g
    exact st (uniq s t (rT s hs) (rT t ht) a (List.mem_toFinset.mp h) (List.mem_toFinset.mp g))

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
