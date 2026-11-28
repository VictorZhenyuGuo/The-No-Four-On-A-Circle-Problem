import NoFourOnACircleV3_3_HostPaperReferenceBranches
import NoFourOnACircleV3_3_HostCleanFrozenTemplate

/-! # Reading the one shared complete record at its exact model probability -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem concrete_record_mass {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site)
    (v : Option (line n host (point (direction (R n) i)) (point p))×Option (line n host (point (direction (R n) i)) (point p))) :
    let d:=direction (R n) i;let m:=(HostTransfer.modelData E).model
    independent (atLine d p v.1 v.2) E.α E.β E.H=m.recordDensity d p (siteRecord v)/(n:ℚ)^recordSize (siteRecord v) :=by
  intro d m
  have lam : m.lambda d p=(Fintype.card (line n host (point d) (point p)):ℚ)/n:=by rw [Model.lambda,line_cardinal E d p];rfl
  obtain ⟨u,w⟩:=v
  cases u with
  | none=>cases w <;> simp only [atLine,independent,HostFrozenLine.density,size,siteRecord,Model.recordDensity,recordSize,lam,
            Option.toList_none,Option.toList_some,List.length_nil,List.length_cons] <;> dsimp only [m,HostTransfer.modelData,HostThird.Data.model] <;> ring
  | some u=>cases w with
    | none=>simp only [atLine,independent,HostFrozenLine.density,size,siteRecord,Model.recordDensity,recordSize,lam,
            Option.toList_none,Option.toList_some,List.length_nil,List.length_cons];dsimp only [m,HostTransfer.modelData,HostThird.Data.model];ring
    | some w=>change E.α*E.β*K n host E.H (point d) u w/(n:ℚ)^2=E.α*E.β*m.K d (loc u.val) (loc w.val)/(n:ℚ)^2
              rw [ref_kernel E i p u w]

theorem same_reference_line {c n host} (E : HostPopulation.Construction c n host) (d p x : Site) (alignedPx : aligned d p x=true) : 
    (HostTransfer.modelData E).model.line d p=(HostTransfer.modelData E).model.line d x :=by
  have predicates : aligned d p=aligned d x:=by
    funext z;apply Bool.eq_iff_iff.mpr;rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr alignedPx]
  change (HostTransfer.modelData E).sites.filter (aligned d p)=(HostTransfer.modelData E).sites.filter (aligned d x)
  rw [predicates]

theorem same_density_line {c n host} (E : HostPopulation.Construction c n host) (d p x : Site) (ax : aligned d p x=true) (v : LineRecords.Record Site) :
    (HostTransfer.modelData E).model.recordDensity d p v=(HostTransfer.modelData E).model.recordDensity d x v :=by
  cases v <;> simp only [Model.recordDensity,Model.lambda,same_reference_line E d p x ax]

def unpinnedRole {β : Type*} {r} (rKey : Key r) (b : Direction) (T : List (Selector r)) : TrialRole β :=
  if keepForced b (direction r rKey.1) then .kept else .positives (testLabel T rKey false) (testLabel T rKey true)

theorem unpinned_allowed {β} {r} (k : Key r) (b : Direction) (T : List (Selector r)) :
    (unpinnedRole (β:=β) k b T).allowed (direction r k.1) :=by
  cases h:keepForced b (direction r k.1) with
  | true=>simp [unpinnedRole,h,TrialRole.allowed]
  | false=>simpa [unpinnedRole,h,TrialRole.allowed] using keepForced_full b _ h

def commonWeight {c n host p q U V} (E : HostPopulation.Construction c n host) (root : Slots p q U V) (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val))
    (dual : Bool) (b : Direction) (T : List (Selector (R n))) (k : Slots p q U V) (w : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) :=
  if eq:k=root then
    if (eq ▸ w)=v then (HostTransfer.modelData E).model.response b p (siteRecord v) true none*(if dual then (HostTransfer.modelData E).model.response b q (siteRecord v) true none else 1) else 0
  else trialPay (n:=n) (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot p q U k.val) (unpinnedRole k.val b T) w

theorem common_weight_sum {c n host p q U V} (E : HostPopulation.Construction c n host) (root : Slots p q U V)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val)) (dual : Bool) (b : Direction) (T : List (Selector (R n)))
    (pg : p∈(HostTransfer.modelData E).sites) (qg : q∈(HostTransfer.modelData E).sites) (k : Slots p q U V) :
    let d:=direction (R n) k.val.1;let x:=pivot p q U k.val;let m:=(HostTransfer.modelData E).model
    (∑w : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val),
      independent (atLine d x w.1 w.2) E.α E.β E.H*commonWeight (V:=V) E root v dual b T k w)=
    if k=root then m.recordDensity d x (siteRecord v)/(n:ℚ)^recordSize (siteRecord v)*
      (m.response b p (siteRecord v) true none*(if dual then m.response b q (siteRecord v) true none else 1))
    else trialMean E d x (unpinnedRole k.val b T) :=by
  intro d x m
  by_cases same:k=root
  · subst k
    rw [if_pos rfl,Finset.sum_eq_single v]
    · rw [show independent (atLine d x v.1 v.2) E.α E.β E.H=m.recordDensity d x (siteRecord v)/(n:ℚ)^recordSize (siteRecord v) from concrete_record_mass E root.val.1 x v];simp [commonWeight,m]
    · intro w _ ne;simp [commonWeight,ne]
    · exact fun no=>(no (Finset.mem_univ _)).elim
  · simp only [commonWeight,dif_neg same,if_neg same]
    apply trial_integration E k.val.1 x _ _ (unpinned_allowed ..)
    unfold x pivot;split <;> assumption

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
