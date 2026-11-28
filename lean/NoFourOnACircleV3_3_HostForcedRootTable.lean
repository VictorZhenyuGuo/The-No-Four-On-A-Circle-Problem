import NoFourOnACircleV3_3_HostRootTableWeights
import NoFourOnACircleV3_2_ForcedRootTable

/-! # The two compulsory reflected partners and the original kept-root weights -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

structure Hook {r : ℕ} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U V : Finset (Index r)) where
  root : Site
  mark : Site
  i : Index r
  member : key root i∈merged p q U V
  board : mark∈grid n
  allowed : point mark∈host
  parallel : aligned (direction r i) root mark=true

def tagged {r n host p q U V} (h : @Hook r n host p q U V) (F : Table n host p q U V) (tag : Bool) : Prop :=
  hasLabel tag (F ⟨_,h.member⟩) (markAt p q h.root U V h.i h.member h.mark h.board h.allowed h.parallel)

def isOld {r n host p q U V} (h : @Hook r n host p q U V) (F : Table n host p q U V) := tagged h F false ∨ tagged h F true

theorem observed_old {c n host} (E : HostPopulation.Construction c n host) {p q U V} (h : @Hook (R n) n host p q U V) (j : E.population.Ω) :
    isOld h (physicalTable E p q U V j) ↔ h.mark∈HostTransfer.first E j++HostTransfer.second E j := by
  have tag:=compulsory_label E p q h.root U V h.i h.member h.mark h.board h.allowed h.parallel
  exact (or_congr (tag false j) (tag true j)).trans List.mem_append.symm

structure Forced {r : ℕ} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U V : Finset (Index r)) (e : Chord) where
  i : Index r
  member : key e.1 i∈merged p q U V
  point₁ : e.1∈grid n
  point₂ : e.2∈grid n
  host₁ : point e.1∈host
  host₂ : point e.2∈host
  alignedPair : aligned (direction r i) e.1 e.2=true

def Forced.candidate {r n host p q U V e} (h : @Forced r n host p q U V e) : Hook n host p q U V :=
  ⟨e.1,e.1,h.i,h.member,h.point₁,h.host₁,by simp [aligned]⟩

def Forced.partner {r n host p q U V e} (h : @Forced r n host p q U V e) : Hook n host p q U V :=
  ⟨e.1,e.2,h.i,h.member,h.point₂,h.host₂,h.alignedPair⟩

def Forced.prefactor {r n host p q U V e} (h : @Forced r n host p q U V e) (m : Model) (F : Table n host p q U V) :=
  (2*m.G e.1)⁻¹*(if isOld h.partner F then 1 else 0)*(if isOld h.candidate F then 0 else 1)

def physicalForcing {n r host} (i : Index r) (z : ℤ) (e : Chord)
    (eOn : e∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (h1 : point e.1∈host) (h2 : point e.2∈host)
    (p q : Site) (U V : Finset (Index r)) (hk : key e.1 i∈merged p q U V) : Forced n host p q U V e :=
  ⟨i,hk,((mem_pairs ..).mp eOn).1,((mem_pairs ..).mp eOn).2.1,h1,h2,(reflecting_alignment i z e eOn).2⟩

export MergedRootLines (indexes index_directions)

theorem observed_prefactor {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n)) {p q U V e}
    (h : @Forced (R n) n host p q U V e) (keep : Direction→Bool) (j : E.population.Ω) :
    eval (HostTransfer.first E j) (HostTransfer.second E j) (keptRoot m n e keep)=h.prefactor m (physicalTable E p q U V j)*
      eval (HostTransfer.first E j) (HostTransfer.second E j) (lineProduct m (grid n) e.1 ((indexes (R n) keep).map (direction (R n)))) := by
  rw [keptRoot,eval_times,scalar_eval,eval_times,old_eval,eval_times,eval_singleton_empty,index_directions,←dm,
    Forced.prefactor,propext (observed_old E h.partner j),propext (observed_old E h.candidate j)]
  dsimp only [Forced.candidate,Forced.partner]
  ring

/-- The actual two-root polynomial, with the original normalizations and
both required old marks, is integrated over one physical table. -/
theorem forced_pair_integral {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n)) (e f : Chord)
    (U V : Finset (Index (R n))) (he : Forced n host e.1 f.1 U V e) (hf : Forced n host e.1 f.1 U V f)
    (u v : Direction→Bool) (left : ∀i∈indexes (R n) u,key e.1 i∈merged e.1 f.1 U V)
    (right : ∀i∈indexes (R n) v,key f.1 i∈merged e.1 f.1 U V) :
    let D:=indexes (R n) u
    let J:=indexes (R n) v
    let axes (F : Table n host e.1 f.1 U V):=(tableAxes F e.1 D++tableAxes F f.1 J).toFinset
    (∑j∈HostTransfer.atoms E,E.population.mass j*eval (HostTransfer.first E j) (HostTransfer.second E j) (times (keptRoot m n e u) (keptRoot m n f v)))=
      ∑F : Table n host e.1 f.1 U V,(he.prefactor m F*hf.prefactor m F*lineResponse m F e.1 D*lineResponse m F f.1 J)*
        recordVacancy E (demands n host e.1 f.1 U V F) (axes F) := by
  intro D J axes
  rw [←dual_line_integral E m dm e.1 f.1 U V D J left right (fun F=>he.prefactor m F*hf.prefactor m F)]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_times,observed_prefactor E m dm he u j,observed_prefactor E m dm hf v j]
  dsimp only [D,J]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
