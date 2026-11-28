import NoFourOnACircleV3_2_RootTableWeights

/-! # The two compulsory reflected partners and the original kept-root weights -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

structure Hook {r : ℕ} (n : ℕ) (p q : Site) (U V : Finset (Index r)) where
  root : Site
  mark : Site
  i : Index r
  member : key root i∈merged p q U V
  board : mark∈grid n
  parallel : aligned (direction r i) root mark=true

def tagged {r n p q U V} (h : @Hook r n p q U V) (F : Table n p q U V) (tag : Bool) : Prop :=
  hasLabel tag (F ⟨_,h.member⟩) (markAt p q h.root U V h.i h.member h.mark h.board h.parallel)

def isOld {r n p q U V} (h : @Hook r n p q U V) (F : Table n p q U V) := tagged h F false ∨ tagged h F true

theorem observed_old {c n} (E : Construction c n) {p q U V} (h : @Hook (R n) n p q U V) (j : E.population.Ω) :
    isOld h (physicalTable E p q U V j) ↔ h.mark∈(asExperiment E).first j++(asExperiment E).second j := by
  have tag:=compulsory_label E p q h.root U V h.i h.member h.mark h.board h.parallel
  exact (or_congr (tag false j) (tag true j)).trans List.mem_append.symm

structure Forced {r : ℕ} (n : ℕ) (p q : Site) (U V : Finset (Index r)) (e : Chord) where
  i : Index r
  member : key e.1 i∈merged p q U V
  point₁ : e.1∈grid n
  point₂ : e.2∈grid n
  alignedPair : aligned (direction r i) e.1 e.2=true

def Forced.candidate {r n p q U V e} (h : @Forced r n p q U V e) : Hook n p q U V :=
  ⟨e.1,e.1,h.i,h.member,h.point₁,by simp [aligned]⟩

def Forced.partner {r n p q U V e} (h : @Forced r n p q U V e) : Hook n p q U V :=
  ⟨e.1,e.2,h.i,h.member,h.point₂,h.alignedPair⟩

def Forced.prefactor {r n p q U V e} (h : @Forced r n p q U V e) (m : Model) (F : Table n p q U V) :=
  (2*m.G e.1)⁻¹*(if isOld h.partner F then 1 else 0)*(if isOld h.candidate F then 0 else 1)

def physicalForcing {n r} (i : Index r) (z : ℤ) (e : Chord)
    (eOn : e∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (p q : Site) (U V : Finset (Index r)) (hk : key e.1 i∈merged p q U V) : Forced n p q U V e :=
  ⟨i,hk,((mem_pairs ..).mp eOn).1,((mem_pairs ..).mp eOn).2.1,(reflecting_alignment i z e eOn).2⟩

def indexes (r : ℕ) (keep : Direction→Bool) :=
  (List.finRange (inventory r).length).filter (keep ∘ direction r)

theorem index_directions (r : ℕ) (keep : Direction→Bool) : (indexes r keep).map (direction r)=(inventory r).filter keep := by
  unfold indexes
  rw [←List.filter_map]
  congr 1
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_get (inventory r)

theorem observed_prefactor {c n} (E : Construction c n) (m : Model) (dm : m.dirs=inventory (R n)) {p q U V e}
    (h : @Forced (R n) n p q U V e) (keep : Direction→Bool) (j : E.population.Ω) :
    let M:=asExperiment E
    eval (M.first j) (M.second j) (keptRoot m n e keep)=h.prefactor m (physicalTable E p q U V j)*
      eval (M.first j) (M.second j) (lineProduct m (grid n) e.1 ((indexes (R n) keep).map (direction (R n)))) := by
  dsimp only
  rw [keptRoot,eval_times,scalar_eval,eval_times,old_eval,eval_times,eval_singleton_empty,index_directions,←dm,
    Forced.prefactor,propext (observed_old E h.partner j),propext (observed_old E h.candidate j)]
  dsimp only [Forced.candidate,Forced.partner]
  ring

/-- The actual two-root polynomial, with the original normalizations and
both required old marks, is integrated over one physical table. -/
theorem forced_pair_integral {c n} (E : Construction c n) (m : Model) (dm : m.dirs=inventory (R n)) (e f : Chord)
    (U V : Finset (Index (R n))) (he : Forced n e.1 f.1 U V e) (hf : Forced n e.1 f.1 U V f)
    (u v : Direction→Bool) (left : ∀i∈indexes (R n) u,key e.1 i∈merged e.1 f.1 U V)
    (right : ∀i∈indexes (R n) v,key f.1 i∈merged e.1 f.1 U V) :
    let M:=asExperiment E
    let D:=indexes (R n) u
    let J:=indexes (R n) v
    let axes (F : Table n e.1 f.1 U V):=(tableAxes F e.1 D++tableAxes F f.1 J).toFinset
    (∑j∈M.atoms,M.law.mass j*eval (M.first j) (M.second j) (times (keptRoot m n e u) (keptRoot m n f v)))=
      ∑F : Table n e.1 f.1 U V,(he.prefactor m F*hf.prefactor m F*lineResponse m F e.1 D*lineResponse m F f.1 J)*
        recordVacancy E (demands n e.1 f.1 U V F) (axes F) := by
  intro M D J axes
  rw [←dual_line_integral E m dm e.1 f.1 U V D J left right (fun F=>he.prefactor m F*hf.prefactor m F)]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_times,observed_prefactor E m dm he u j,observed_prefactor E m dm hf v j]
  dsimp only [D,J]
  ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
