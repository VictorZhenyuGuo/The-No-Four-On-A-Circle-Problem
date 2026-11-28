import NoFourOnACircleV3_2_RootRecordKeys

/-! # The actual crossing residual on the manuscript's retained root sums -/
namespace NoFourCircle.ThirdLayer.RootSlots
open FirstSource RootTestGeometry RootTestVariance TwoColourPopulation PaperScale TwoAxisRoots AxisVacancy
open FrozenLine PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A line may be represented by any base point along the supporting line
of one of the two actual roots. -/
def based {n} (r : Demand n) (p q : Site) := ∃b,aligned (loc r.d) (root b p q) (loc r.p)=true

private theorem dir_in {d r} (h : d∈dirs r) : loc d∈FirstDirections.heavy r := by
  obtain ⟨f,hf,eq⟩:=List.mem_map.mp h;rw [←eq];exact Finset.mem_toList.mp hf

private theorem joins {n} (r : Demand n) (p q : Site) (b : based r p q) (z : GridPoint) (on : z∈line n r.d r.p) :
    ∃i,aligned (loc r.d) (root i p q) (loc z)=true := by
  obtain ⟨i,h⟩:=b;refine ⟨i,?_⟩
  have g : parallel r.d r.p z:=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp on)).2
  have along : aligned (loc r.d) (loc r.p) (loc z)=true:=decide_eq_true g
  simp only [aligned,decide_eq_true_eq] at along h ⊢;linarith only [h,along]

private theorem contradiction_det {d e : GridPoint} (h : loc d=loc e) (det : d.x*e.y-d.y*e.x≠0) : False := by
  have eq : d=e:=congrArg point h
  subst e;exact det (by ring)

/-- For a common frozen line the intersection of two transverse supporting
lines avoids every compulsory mark automatically. The complete actual
signed sub-sum thus gains one old-site probability. -/
theorem common_crossing {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (p q : Site) (M : Finset Site) (d : Direction) (heavy : d∈FirstDirections.heavy (R n))
    (along : aligned d p q=true) (on : ∀x∈M,aligned d p x=true) (regular : ¬TwoLineRoots.bad M p q)
    (frozen : desired r⊆M) (i j : ι) (bi : based (r i) p q) (bj : based (r j) p q) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0) (a0 : 0≤E.α) (a1 : E.α≤1)
    (order : (desired r).card+1≤(B n)^10001) :
    |∑u∈meet r i j a b,coefficient r u*trueEntry E r u|≤(4:ℚ)^Fintype.card ι*(4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+1)) := by
  apply actual_crossing E r hd i j a b det _ a0 a1 order
  intro z hz pin;obtain ⟨za,zb⟩:=Finset.mem_inter.mp hz
  obtain ⟨k,ik⟩:=joins (r i) p q bi z za;obtain ⟨l,jl⟩:=joins (r j) p q bj z zb
  have layout:=(common_layout d heavy p q M along on regular).2
  have s:=(layout k (loc (r i).d) (dir_in (hd i)) (loc z) (frozen pin)).mp ik
  have t:=(layout l (loc (r j).d) (dir_in (hd j)) (loc z) (frozen pin)).mp jl
  exact contradiction_det (s.trans t.symm) det

/-- For the reflected common-axis policy the same gain follows from the
actual endpoint exclusions, including a free line on either side. -/
theorem reflected_crossing {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (d : Direction) (heavy : d∈FirstDirections.heavy (R n)) (A : Axis) (x y : Chord)
    (hx : x∈reflectedPairs (grid n) (aligned d) A) (hy : y∈reflectedPairs (grid n) (aligned d) A)
    (regular : ¬Exceptional (FirstDirections.heavy (R n)) x y)
    (frozen : desired r⊆{x.2,y.2}) (i j : ι) (bi : based (r i) x.1 y.1) (bj : based (r j) x.1 y.1) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0) (a0 : 0≤E.α) (a1 : E.α≤1)
    (order : (desired r).card+1≤(B n)^10001) :
    |∑u∈meet r i j a b,coefficient r u*trueEntry E r u|≤(4:ℚ)^Fintype.card ι*(4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+1)) := by
  apply actual_crossing E r hd i j a b det _ a0 a1 order
  intro z hz pin;obtain ⟨za,zb⟩:=Finset.mem_inter.mp hz
  obtain ⟨k,ik⟩:=joins (r i) _ _ bi z za;obtain ⟨l,jl⟩:=joins (r j) _ _ bj z zb
  have old : ∃t,loc z=root t x.2 y.2 := by
    rcases Finset.mem_insert.mp (frozen pin) with m|m
    · exact ⟨false,m⟩
    · exact ⟨true,Finset.mem_singleton.mp m⟩
  obtain ⟨t,pair⟩:=old
  rw [pair] at ik jl
  have layout:=(reflected_layout d heavy A x y hx hy regular).2
  have s:=((layout k t (loc (r i).d) (dir_in (hd i))).mp ik).2
  have t':=((layout l t (loc (r j).d) (dir_in (hd j))).mp jl).2
  exact contradiction_det (s.trans t'.symm) det

end
end NoFourCircle.ThirdLayer.RootSlots
