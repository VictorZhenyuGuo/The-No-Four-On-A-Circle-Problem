import NoFourOnACircleV3_3_DiagonalOverview

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open JointPattern.Grid RootTestGeometry AxisAssignments.AllLine FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Slot := Σ _k : Bool × ℕ, ℕ × ℕ

def candidates (n : ℕ) : Finset Slot :=
  (keys n).sigma (fun k=>((Finset.range k.2)×ˢ(Finset.range k.2)).filter (fun ij=>ij.1≠ij.2))

def endpoints (n : ℕ) (s : Slot) : GridPoint × GridPoint :=
  (site n s.1 s.2.1,site n s.1 s.2.2)

theorem candidate_mem {n : ℕ} {s : Slot} (hs : s∈candidates n) :
    s.1∈keys n ∧ s.2.1<s.1.2 ∧ s.2.2<s.1.2 ∧ s.2.1≠s.2.2 := by
  simpa only [candidates,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product,
    Finset.mem_range,and_assoc] using hs

theorem endpoints_injective (n : ℕ) : Set.InjOn (endpoints n) (candidates n : Set Slot) := by
  intro a ha b hb eq
  obtain ⟨ak,ai,aj,_⟩:=candidate_mem ha
  obtain ⟨bk,bi,bj,_⟩:=candidate_mem hb
  have one:=congrArg Prod.fst eq
  have two:=congrArg Prod.snd eq
  have keq : a.1=b.1:=by
    have h:=congrArg (SpecialProjection.address n .rising) one
    dsimp only [endpoints] at h
    rw [site_address ak ai,site_address bk bi] at h
    exact h
  rcases a with ⟨k,i,j⟩
  rcases b with ⟨l,u,v⟩
  dsimp only at keq
  subst l
  have ieq : i=u:=site_injective n k one
  have jeq : j=v:=site_injective n k two
  subst u;subst v;rfl

/-- Ordered by colour, not by a chosen orientation; disjoint colours make
each unordered old chord appear exactly once. -/
def geometricOldChords (S T : Finset GridPoint) : Finset (GridPoint × GridPoint) :=
  (S×ˢT).filter (fun pq=>pq.1≠pq.2 ∧ parallel (JointPattern.Grid.dir .rising) pq.1 pq.2)

def selected (n : ℕ) (S T : List GridPoint) : Finset Slot :=
  (candidates n).filter (fun a=>(endpoints n a).1∈S ∧ (endpoints n a).2∈T)

theorem selected_image {n : ℕ} (S T : List GridPoint)
    (sboard : ∀p∈S,p∈squarePoints n) (tboard : ∀p∈T,p∈squarePoints n) :
    (selected n S T).image (endpoints n)=geometricOldChords S.toFinset T.toFinset := by
  ext pq
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨hc,old,new⟩:=Finset.mem_filter.mp hs
    obtain ⟨hk,hi,hj,ne⟩:=candidate_mem hc
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr old,List.mem_toFinset.mpr new⟩,
      fun eq=>ne (site_injective n s.1 eq),site_parallel n s.1 s.2.1 s.2.2⟩
  · intro h
    obtain ⟨hpq,ne,along⟩:=Finset.mem_filter.mp h
    obtain ⟨pm,qm⟩:=Finset.mem_product.mp hpq
    have pboard:=sboard pq.1 (List.mem_toFinset.mp pm)
    have qboard:=tboard pq.2 (List.mem_toFinset.mp qm)
    obtain ⟨pk,pi,pe⟩:=coordinates pq.1 pboard
    obtain ⟨qk,qi,qe⟩:=coordinates pq.2 qboard
    have same:=SpecialProjection.addr_eq n .rising along
    rw [←same] at qi qe
    let a : Slot:=⟨SpecialProjection.address n .rising pq.1,
      SpecialProjection.rankOn n .rising pq.1,SpecialProjection.rankOn n .rising pq.2⟩
    have apart : a.2.1≠a.2.2:=by
      intro eq
      have e:site n a.1 a.2.1=site n a.1 a.2.2:=congrArg (site n a.1) eq
      rw [pe,qe] at e
      exact ne e
    have hc : a∈candidates n:=by
      simp only [candidates,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨pk,⟨pi,qi⟩,apart⟩
    have ea : endpoints n a=pq:=Prod.ext pe qe
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hc,?_⟩,ea⟩
    rw [ea]
    exact ⟨List.mem_toFinset.mp pm,List.mem_toFinset.mp qm⟩

theorem selected_card (n : ℕ) (S T : List GridPoint) :
    (selected n S T).card=oldChords n S T := by
  unfold selected candidates oldChords
  rw [Finset.card_filter]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl;intro k _
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases ne : i≠j <;>
    by_cases old : site n k i∈S <;> by_cases new : site n k j∈T <;>
    simp [endpoints,ne,old,new]

/-- The statistic used in the expectation theorem is the literal number
of geometric diagonal chords between the two sampled point sets. -/
theorem old_chords_card {n : ℕ} (S T : List GridPoint)
    (sboard : ∀p∈S,p∈squarePoints n) (tboard : ∀p∈T,p∈squarePoints n) :
    oldChords n S T=(geometricOldChords S.toFinset T.toFinset).card := by
  rw [←selected_image S T sboard tboard,Finset.card_image_iff.mpr]
  · exact (selected_card n S T).symm
  · exact (endpoints_injective n).mono (Finset.filter_subset ..)

end
end NoFourCircle.DiagonalOverview
