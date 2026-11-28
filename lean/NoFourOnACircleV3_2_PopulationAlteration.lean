import NoFourOnACircleV3_2_ThirdUnionSpread

/-! # The finite alteration experiment induced by a population of subsets of the square -/
namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open TwoColourPopulation Alteration JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable

def key (q : Quad) := (q.sites.map loc).toFinset

def fourSites (a b c d : GridPoint) := key ⟨a,b,c,d⟩

def orderedSites (n : ℕ) (S : Finset Site) := (squarePoints n).filter (fun p=>decide (loc p∈S))

theorem ordered_card {n} (S : Finset Site) (host : S⊆grid n) : (orderedSites n S).length=S.card:=by
  let L:=orderedSites n S
  have nd : L.Nodup:=(gridRows_nodup n 0 n).filter _
  have same : L.toFinset.image loc=S:=by
    ext p;constructor
    · rintro h;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    · intro hp;exact Finset.mem_image.mpr ⟨point p,List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨grid_point (host hp),decide_eq_true hp⟩),rfl⟩
  change L.length=S.card
  rw [←List.toFinset_card_of_nodup nd,←same,Finset.card_image_of_injective _ (show Function.Injective loc from fun a b h=>congrArg point h)]

def representatives (z : Finset Site) : Quad :=
  if h : ∃q : Quad,key q=z then h.choose else ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

theorem represents (q : Quad) : key (representatives (key q))=key q:=by
  have h : ∃p : Quad,key p=key q:=⟨q,rfl⟩
  unfold representatives;rw [dif_pos h];exact h.choose_spec

def present (A : Finset (Finset Site)) (S : Finset Site):=A.filter (fun z=>z⊆S)

def trial {n : ℕ} (P : Population (Finset Site)) (A : Finset (Finset Site)) (o : P.Ω) : Trial :=
  ⟨orderedSites n (P.outcome o),((present A (P.outcome o)).toList.map representatives),P.mass o⟩

def cover (P : Population (Finset Site)) (A : Finset (Finset Site)) : Prop :=
  ∀o (p q r s : GridPoint),FourDistinct p q r s → liftedDet p q r s=0 →
    fourSites p q r s⊆P.outcome o → fourSites p q r s∈A

private theorem key_member (q : Quad) (p : GridPoint) : loc p∈key q ↔ p∈q.sites:=by
  simp only [key,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨s,hs,eq⟩=>(show s=p from congrArg point eq) ▸ hs,fun hp=>⟨p,hp,rfl⟩⟩

theorem trial_cover {n} (P : Population (Finset Site)) (A : Finset (Finset Site)) (ok : cover P A) (o : P.Ω) :
    CoversForbidden (trial (n:=n) P A o).sites (trial (n:=n) P A o).obstructions:=by
  intro p hp q hq r hr s hs bad
  let Q : Quad:=⟨p,q,r,s⟩
  have m (x : GridPoint) (hx : x∈(trial (n:=n) P A o).sites) : loc x∈P.outcome o:=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have sub : key Q⊆P.outcome o:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hz)
    change x∈[p,q,r,s] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e|e|e <;> subst x <;> apply m <;> assumption
  have mem := ok o p q r s bad.1 bad.2 sub
  refine ⟨representatives (key Q),List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨mem,sub⟩),rfl⟩,?_⟩
  intro x;change x∈(representatives (key Q)).sites ↔ x∈Q.sites
  rw [←key_member,represents,key_member]

def experiment {n} (P : Population (Finset Site)) (A : Finset (Finset Site)) (ok : cover P A) :
    FiniteExperiment (squarePoints n) where
  trials:=Finset.univ.toList.map (trial (n:=n) P A)
  nonnegative:=by intro a ha;obtain ⟨o,_,rfl⟩:=List.mem_map.mp ha;exact P.nonneg o
  normalized:=by
    simp only [List.map_map]
    change ((Finset.univ.toList.map P.mass).sum)=1
    rw [←List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset];exact P.total
  inHost:=by intro a ha;obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha;exact List.filter_sublist
  distinct:=by intro a ha;obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha;exact (gridRows_nodup n 0 n).filter _
  cover:=by intro a ha;obtain ⟨o,_,rfl⟩:=List.mem_map.mp ha;exact trial_cover P A ok o

theorem size_mean {n} (P : Population (Finset Site)) (A) (ok : cover P A) (host : ∀o,P.outcome o⊆grid n) :
    expectedSize (experiment (n:=n) P A ok).trials=P.average (fun S=>(S.card:ℚ)):=by
  unfold expectedSize experiment
  simp only [List.map_map]
  rw [←List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  apply Finset.sum_congr rfl;intro o _
  change P.mass o*((orderedSites n (P.outcome o)).length:ℚ)=_
  rw [ordered_card _ (host o)]

theorem obstruction_mean {n} (P : Population (Finset Site)) (A) (ok : cover P A) :
    expectedObstructions (experiment (n:=n) P A ok).trials=∑z∈A,P.average (fun S=>event S z):=by
  unfold expectedObstructions experiment
  simp only [List.map_map]
  rw [←List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  unfold Population.average;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro o _
  change P.mass o*(((present A (P.outcome o)).toList.map representatives).length:ℚ)=_
  rw [List.length_map,Finset.length_toList,←Finset.mul_sum]
  apply congrArg (P.mass o*·)
  simp [present,event,Finset.sum_boole]

end
end NoFourCircle.SquareDeletion
