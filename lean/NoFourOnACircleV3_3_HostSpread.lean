import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_2_OldSpread

/-! # Uniform spread of the actual host old union -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open HostPopulation TwoColourPopulation FirstDirections FirstSource FirstLineGraph SecondGraph JointPattern
open SourceMatching RootTestVariance RowConditional PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1000000

def val {c n host} (E : HostPopulation.Construction c n host) (o : List GridPoint) (Q : List (FirstLineGraph.Site n)) :=
  HostSecondSampler.actualProb E.window E.positive host (oldSites n o) E.H E.σ E.width E.minDegree E.maxDegree Q

private theorem occurs_sites (g : List GridPoint) (I : Finset ThirdLayer.Site) :
    occurs (I.toList.map point) g=(if ∀x∈I,x∈g.map loc then 1 else 0) := by
  have mem (x : ThirdLayer.Site) : point x∈g ↔ x∈g.map loc := by
    constructor
    · intro h;exact List.mem_map.mpr ⟨point x,h,rfl⟩
    · rintro h;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact hp
  simp [occurs,mem]

private theorem occurs_coordinates {n} (g : List GridPoint) (Q : List (FirstLineGraph.Site n)) :
    occurs (Q.map label) g=(if ∀x∈(Q.map coordinates).toFinset,x∈g.map loc then 1 else 0) := by
  have mem (x : FirstLineGraph.Site n) : label x∈g ↔ coordinates x∈g.map loc := by
    constructor
    · intro h;exact List.mem_map.mpr ⟨label x,h,rfl⟩
    · intro h;obtain ⟨p,hp,e⟩:=List.mem_map.mp h
      have eq : p=label x := congrArg point e
      rwa [←eq]
  simp [occurs,mem]

/-- A physical finite set of queried sites gives exactly the conditional
event previously analyzed in Lemma 3.1. The finite population is independent
of every query. Atoms of zero mass are dropped once and for all. -/
theorem joint_probability {c n host} (E : HostPopulation.Construction c n host) (I : Finset ThirdLayer.Site) (Q : List (FirstLineGraph.Site n)) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I (Q.map coordinates).toFinset =
      mean E.prior (fun o=>occurs (I.toList.map point) o*(val E) o Q) := by
  have exactlaw := HostPopulation.joint_event E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree (I.toList.map point) Q
  change E.population.average _=_ at exactlaw
  unfold val
  rw [←exactlaw,Population.average]
  change (∑i∈(atoms E),@ite ℚ ((∀x∈I,x∈(first E) i) ∧ (∀x∈(Q.map coordinates).toFinset,x∈(second E) i))
    (Classical.propDecidable _) (E.population.mass i) 0)=_
  rw [atoms,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [occurs_sites,occurs_coordinates]
  change (if 0<E.population.mass i then (@ite ℚ ((∀x∈I,x∈(first E) i) ∧ (∀x∈(Q.map coordinates).toFinset,x∈(second E) i)) (Classical.propDecidable _) (E.population.mass i) 0) else 0)= E.population.mass i*((if ∀x∈I,x∈(first E) i then 1 else 0)*
    (if ∀x∈(Q.map coordinates).toFinset,x∈(second E) i then 1 else 0))
  by_cases m : 0<E.population.mass i
  · rw [if_pos m]
    by_cases f : ∀x∈I,x∈(first E) i
    · by_cases s : ∀x∈(Q.map coordinates).toFinset,x∈(second E) i
      · rw [if_pos ⟨f,s⟩,if_pos f,if_pos s,mul_one,mul_one]
      · rw [if_neg (fun h=>s h.2),if_neg s,mul_zero,mul_zero]
    · rw [if_neg (fun h=>f h.1),if_neg f,zero_mul,mul_zero]
  · have z:=le_antisymm (le_of_not_gt m) (E.population.nonneg i)
    simp [z]

theorem first_probability {c n host} (E : HostPopulation.Construction c n host) (I : Finset ThirdLayer.Site) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I ∅ =
      inclusion E.prior (I.toList.map point) := by
  rw [physical_average]
  simpa [occurs,HostPopulation.Construction.population] using
    HostPopulation.unconditional_empty E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree (I.toList.map point)

theorem outside_probability {c n host} (E : HostPopulation.Construction c n host)
    (I Q : Finset ThirdLayer.Site) (outside : ¬ Q ⊆ grid n) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I Q = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  rintro ⟨_,hit⟩
  exact outside (fun x hx => second_in_grid E j x (hit x hx))

theorem spread_from_first {c n host} (E : HostPopulation.Construction c n host) (hs : 0≤E.σ) (I : Finset ThirdLayer.Site)
    (Q : List (FirstLineGraph.Site n)) (nd : Q.Nodup) (ne : Q≠[]) (degree : Q.length≤(B n)^10001) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I (Q.map coordinates).toFinset ≤
      inclusion E.prior (I.toList.map point)*(2*(W E.H/n)^Q.length) := by
  rw [joint_probability,inclusion,←PaperPattern.as_mean,←PaperPattern.as_mean,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let o:=E.prior.outcomes.get i
  have e:=HostSecondSampler.all_histories_upper E.window E.positive host (oldSites n o) E.H E.σ E.width hs
    E.minDegree E.maxDegree Q nd ne degree
  have nonneg : 0≤occurs (I.toList.map point) o := by unfold occurs; split <;> norm_num
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e nonneg) (E.prior.nonnegative _ (List.get_mem _ i))).trans_eq (mul_assoc _ _ _).symm

theorem coarse_first {c n host} (E : HostPopulation.Construction c n host)
    (ml : 0 ≤ E.μ) (nm : (n:ℚ)*E.μ ≤ 1) (I : Finset ThirdLayer.Site)
    (ic : I.card ≤ (B n)^10001) : inclusion E.prior (I.toList.map point) ≤ 2/(n:ℚ)^I.card := by
  let P := I.toList.map point
  have len : P.length = I.card := by simp [P]
  have law := E.firstLaw P (I.nodup_toList.map point_inj) (len ▸ ic)
  have ep : εn n ≤ 1 := zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ B n by have := E.window.base; omega)) (by decide)
  have np : (0:ℚ) < n := by exact_mod_cast E.positive
  by_cases good : HostSource.hostOK host (gridOK n (dirs (R n))) P = true
  · rw [if_pos good] at law
    change (1-εn n)*E.μ^P.length ≤ _ ∧ _ ≤ (1+εn n)*E.μ^P.length at law
    have mu : E.μ ≤ 1/(n:ℚ) := (le_div_iff₀ np).mpr (by linarith only [nm])
    have pows := pow_le_pow_left₀ ml mu I.card
    have top := (law.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ep] : 1+εn n ≤ 2) (pow_nonneg ml _)))
    rw [len] at top
    exact top.trans ((mul_le_mul_of_nonneg_left pows (by norm_num)).trans_eq (by rw [div_pow,one_pow]; ring))
  · rw [if_neg good] at law
    change inclusion E.prior P ≤ _
    rw [law]
    positivity

def oldUnion {c n host} (E : HostPopulation.Construction c n host) (i : E.population.Ω) : Finset ThirdLayer.Site :=
  ((first E) i).toFinset∪((second E) i).toFinset

theorem all_colours {c n host} (E : HostPopulation.Construction c n host) (ml : 0 ≤ E.μ) (nm : (n:ℚ)*E.μ ≤ 1) (hs : 0≤E.σ)
    (I Q : Finset ThirdLayer.Site) (ic : I.card≤(B n)^10001) (qc : Q.card≤(B n)^10001) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I Q ≤
      4*(W E.H/(n:ℚ))^(I.card+Q.card) := by
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n from E.positive)
  have w1 : 1≤W E.H := one_le_pow₀ (by linarith [E.width] : (1:ℚ)≤1+E.H)
  have old:=coarse_first E ml nm I ic
  have rate : 0≤W E.H/(n:ℚ) := div_nonneg (zero_le_one.trans w1) np.le
  have oldrate : 2/(n:ℚ)^I.card ≤ 2*(W E.H/n)^I.card := by
    rw [div_pow,←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith only [one_le_pow₀ w1 (n:=I.card)]) (pow_nonneg np.le _)
  by_cases empty : Q=∅
  · subst Q
    rw [first_probability]
    simp only [Finset.card_empty,Nat.add_zero]
    exact (old.trans oldrate).trans (by linarith only [pow_nonneg rate I.card])
  by_cases inGrid : Q⊆grid n
  · let qs:=indices n Q
    have nd : qs.Nodup:=Finset.nodup_toList _
    have id : (qs.map coordinates).toFinset=Q:=index_label inGrid
    have len : qs.length=Q.card := by rw [←id,List.toFinset_card_of_nodup (nd.map (coordinates_injective n)),List.length_map]
    have ne : qs≠[]:=fun h=>empty (by rw [←id,h];rfl)
    have lim:=spread_from_first E hs I qs nd ne (len ▸qc)
    rw [id,len] at lim
    have m:=(mul_le_mul_of_nonneg_right (old.trans oldrate) (mul_nonneg (by norm_num : (0:ℚ)≤2) (pow_nonneg rate Q.card)))
    exact lim.trans (m.trans_eq (by rw [pow_add];ring))
  · rw [outside_probability E I Q inGrid];positivity

/-- The constant is uniform in the number of unlabelled prescribed old
sites. Every choice of their two layer labels is counted. -/
theorem old_union_spread {c n host} (E : HostPopulation.Construction c n host) (ml : 0 ≤ E.μ) (nm : (n:ℚ)*E.μ ≤ 1) (hs : 0≤E.σ)
    (X : Finset ThirdLayer.Site) (xc : X.card≤(B n)^10001) (xd : X.card≤(B n)^10001) :
    marginal (atoms E) E.population.mass (oldUnion E) X ≤4*((2*W E.H)/(n:ℚ))^X.card := by
  let trial := fun (o : E.population.Ω) (I : Finset ThirdLayer.Site)=>(∀x∈I,x∈(first E) o) ∧ ∀x∈X\I,x∈(second E) o
  have upper (I) (hi : I∈X.powerset) : SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I (X\I)≤4*(W E.H/n)^X.card := by
    have sub:=Finset.mem_powerset.mp hi
    have m:=all_colours E ml nm hs I (X\I) ((Finset.card_le_card sub).trans xc)
      ((Finset.card_le_card Finset.sdiff_subset).trans xd)
    rwa [Nat.add_comm,Finset.card_sdiff_add_card,Finset.union_eq_left.mpr sub] at m
  have trim (o : E.population.Ω) (_ : o∈(atoms E)) : E.population.mass o*event (oldUnion E o) X ≤
      ∑I∈X.powerset,if trial o I then E.population.mass o else 0 := by
    have h0 (I) : 0≤(if trial o I then E.population.mass o else 0) := by split <;> first | exact E.population.nonneg _ | rfl
    by_cases yes : X⊆oldUnion E o
    · let I:=X.filter (fun x=>x∈(first E) o)
      have one : I∈X.powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have good : trial o I:=by
        refine ⟨fun _ hi=>(Finset.mem_filter.mp hi).2,?_⟩
        intro x hx
        obtain ⟨used,no⟩:=Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (yes used) with old|new
        · exact (no (Finset.mem_filter.mpr ⟨used,List.mem_toFinset.mp old⟩)).elim
        · exact List.mem_toFinset.mp new
      have lb:=Finset.single_le_sum (s:=X.powerset) (f:=fun J=>if trial o J then E.population.mass o else 0) (fun J _=>h0 J) one
      simpa only [event,if_pos yes,if_pos good,mul_one] using lb
    · simpa only [event,if_neg yes,mul_zero] using Finset.sum_nonneg (s:=X.powerset) (fun I _=>h0 I)
  unfold marginal
  apply (Finset.sum_le_sum trim).trans
  rw [Finset.sum_comm]
  have value (I) : (∑i∈(atoms E),if trial i I then E.population.mass i else 0)=SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I (X\I) := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : trial o I
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  simp_rw [value]
  apply (Finset.sum_le_sum upper).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2*W E.H)/(n:ℚ)=2*(W E.H/n) by ring,mul_pow];apply le_of_eq;ring

/-- The full weighted probe regularization on the genuine two-colour
population. The power of n is relative to all already specified marks.
Gates may depend on the entire previous history with no independence. -/
theorem physical_probe_regularization {c n host} (E : HostPopulation.Construction c n host) (ml : 0 ≤ E.μ) (nm : (n:ℚ)*E.μ ≤ 1) (hs : 0≤E.σ)
    (T : Finset ThirdLayer.Site) (size : T.card+4≤(B n)^10001) (lim : T.card+4≤(B n)^10001)
    (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (A : Finset Axis)
    (clean : ∀a∈A,∀g∈AxisVacancy.reflectedPairs (grid n) heavy a,¬LocalProbeLoss.ends g⊆T)
    (Y : E.population.Ω→ℚ) (K : ℚ) (kp : 0≤K) (bound : ∀o∈(atoms E),|Y o|≤K)
    (small : 2*W E.H≤n) :
    let U:=2*W E.H
    let tagged := fun o (e : Chord)=>e.1∈(first E) o ∧ e.2∈(second E) o
    |(∑o∈(atoms E),if LocalProbeLoss.occupiedAll n heavy A (tagged o) then E.population.mass o*event (oldUnion E o) T*Y o else 0)-
      (∑o∈(atoms E),if LocalProbeLoss.regularChoices n heavy A D T (tagged o) then E.population.mass o*event (oldUnion E o) T*Y o else 0)|≤
      K*((4*(U/n)^T.card)/n * (A.card*(T.card*(2*U+4*(1+D.card:ℚ)*U^2)) +
        A.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4))) := by
  let U:=2*W E.H
  let tag:=fun o (e : Chord)=>e.1∈(first E) o ∧ e.2∈(second E) o
  have w1 : 1≤W E.H := one_le_pow₀ (by linarith [E.width] : (1:ℚ)≤1+E.H)
  have p:=LocalProbeLoss.weighted_regularization (atoms E) E.population.mass (oldUnion E) (fun o _=>E.population.nonneg o)
    n heavy A D T tag (fun o _ g ht=>by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr ht.1)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (Finset.mem_singleton.mp h ▸ht.2)))
    Y K bound
  refine p.trans (mul_le_mul_of_nonneg_left ?_ kp)
  apply LocalProbeLoss.paper_probe_loss (atoms E) E.population.mass (oldUnion E) (fun o _=>E.population.nonneg o) n E.positive heavy D nz A T 4 U (by norm_num) (by dsimp [U];linarith only [w1]) small _ clean
  exact fun X hx=>old_union_spread E ml nm hs X (hx.trans size) (hx.trans lim)


end
end NoFourCircle.HostTransfer
