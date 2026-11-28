import NoFourOnACircleV3_2_ActualSharedProbe
import NoFourOnACircleV3_2_LocalProbeLoss

/-! # Spread of the old union in the actual two-stage population -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open TwoColourPopulation FirstDirections FirstSource FirstLineGraph SecondGraph JointPattern TwoAxisRoots
open SourceMatching RootTestVariance RowConditional PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

def oldUnion {n} (E : Experiment n) (i : E.law.Ω) : Finset ThirdLayer.Site :=
  (E.first i).toFinset∪(E.second i).toFinset

theorem all_colours {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ) (ap : 0≤α) (a1 : α≤1) (ep : ε≤1)
    (hs : 0≤E.threshold) (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (I Q : Finset ThirdLayer.Site) (ic : I.card≤cap) (qc : Q.card≤(B n)^10001) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I Q ≤
      4*(W E.height/(n:ℚ))^(I.card+Q.card) := by
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n from E.nonempty)
  have w1 : 1≤W E.height := one_le_pow₀ (by linarith [E.height_pos] : (1:ℚ)≤1+E.height)
  have old:=coarse_first E α ε cap ap a1 ep law I ic
  have rate : 0≤W E.height/(n:ℚ) := div_nonneg (zero_le_one.trans w1) np.le
  have oldrate : 2/(n:ℚ)^I.card ≤ 2*(W E.height/n)^I.card := by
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
  · rw [all_joint_probabilities,conditionalCylinder,if_neg inGrid];positivity

/-- The constant is uniform in the number of unlabelled prescribed old
sites. Every choice of their two layer labels is counted. -/
theorem old_union_spread {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ) (ap : 0≤α) (a1 : α≤1) (ep : ε≤1)
    (hs : 0≤E.threshold) (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (X : Finset ThirdLayer.Site) (xc : X.card≤cap) (xd : X.card≤(B n)^10001) :
    marginal E.atoms E.law.mass (oldUnion E) X ≤4*((2*W E.height)/(n:ℚ))^X.card := by
  let trial := fun (o : E.law.Ω) (I : Finset ThirdLayer.Site)=>(∀x∈I,x∈E.first o) ∧ ∀x∈X\I,x∈E.second o
  have upper (I) (hi : I∈X.powerset) : SharedProbe.prob E.atoms E.law.mass E.first E.second I (X\I)≤4*(W E.height/n)^X.card := by
    have sub:=Finset.mem_powerset.mp hi
    have m:=all_colours E α ε cap ap a1 ep hs law I (X\I) ((Finset.card_le_card sub).trans xc)
      ((Finset.card_le_card Finset.sdiff_subset).trans xd)
    rwa [Nat.add_comm,Finset.card_sdiff_add_card,Finset.union_eq_left.mpr sub] at m
  have trim (o : E.law.Ω) (_ : o∈E.atoms) : E.law.mass o*event (oldUnion E o) X ≤
      ∑I∈X.powerset,if trial o I then E.law.mass o else 0 := by
    have h0 (I) : 0≤(if trial o I then E.law.mass o else 0) := by split <;> first | exact E.law.nonneg _ | rfl
    by_cases yes : X⊆oldUnion E o
    · let I:=X.filter (fun x=>x∈E.first o)
      have one : I∈X.powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have good : trial o I:=by
        refine ⟨fun _ hi=>(Finset.mem_filter.mp hi).2,?_⟩
        intro x hx
        obtain ⟨used,no⟩:=Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (yes used) with old|new
        · exact (no (Finset.mem_filter.mpr ⟨used,List.mem_toFinset.mp old⟩)).elim
        · exact List.mem_toFinset.mp new
      have lb:=Finset.single_le_sum (s:=X.powerset) (f:=fun J=>if trial o J then E.law.mass o else 0) (fun J _=>h0 J) one
      simpa only [event,if_pos yes,if_pos good,mul_one] using lb
    · simpa only [event,if_neg yes,mul_zero] using Finset.sum_nonneg (s:=X.powerset) (fun I _=>h0 I)
  unfold marginal
  apply (Finset.sum_le_sum trim).trans
  rw [Finset.sum_comm]
  have value (I) : (∑i∈E.atoms,if trial i I then E.law.mass i else 0)=SharedProbe.prob E.atoms E.law.mass E.first E.second I (X\I) := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : trial o I
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  simp_rw [value]
  apply (Finset.sum_le_sum upper).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2*W E.height)/(n:ℚ)=2*(W E.height/n) by ring,mul_pow];apply le_of_eq;ring

/-- The full weighted probe regularization on the genuine two-colour
population. The power of n is relative to all already specified marks.
Gates may depend on the entire previous history with no independence. -/
theorem physical_probe_regularization {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ) (ap : 0≤α) (a1 : α≤1)
    (ep : ε≤1) (hs : 0≤E.threshold) (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (T : Finset ThirdLayer.Site) (size : T.card+4≤cap) (lim : T.card+4≤(B n)^10001)
    (heavy : Site→Site→Bool) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0)) (A : Finset Axis)
    (clean : ∀a∈A,∀g∈AxisVacancy.reflectedPairs (grid n) heavy a,¬LocalProbeLoss.ends g⊆T)
    (Y : E.law.Ω→ℚ) (K : ℚ) (kp : 0≤K) (bound : ∀o∈E.atoms,|Y o|≤K)
    (small : 2*W E.height≤n) :
    let U:=2*W E.height
    let tagged := fun o (e : Chord)=>e.1∈E.first o ∧ e.2∈E.second o
    |(∑o∈E.atoms,if LocalProbeLoss.occupiedAll n heavy A (tagged o) then E.law.mass o*event (oldUnion E o) T*Y o else 0)-
      (∑o∈E.atoms,if LocalProbeLoss.regularChoices n heavy A D T (tagged o) then E.law.mass o*event (oldUnion E o) T*Y o else 0)|≤
      K*((4*(U/n)^T.card)/n * (A.card*(T.card*(2*U+4*(1+D.card:ℚ)*U^2)) +
        A.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4))) := by
  let U:=2*W E.height
  let tag:=fun o (e : Chord)=>e.1∈E.first o ∧ e.2∈E.second o
  have w1 : 1≤W E.height := one_le_pow₀ (by linarith [E.height_pos] : (1:ℚ)≤1+E.height)
  have p:=LocalProbeLoss.weighted_regularization E.atoms E.law.mass (oldUnion E) (fun o _=>E.law.nonneg o)
    n heavy A D T tag (fun o _ g ht=>by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr ht.1)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (Finset.mem_singleton.mp h ▸ht.2)))
    Y K bound
  refine p.trans (mul_le_mul_of_nonneg_left ?_ kp)
  apply LocalProbeLoss.paper_probe_loss E.atoms E.law.mass (oldUnion E) (fun o _=>E.law.nonneg o) n E.nonempty heavy D nz A T 4 U (by norm_num) (by dsimp [U];linarith only [w1]) small _ clean
  exact fun X hx=>old_union_spread E α ε cap ap a1 ep hs law X (hx.trans size) (hx.trans lim)


end
end NoFourCircle.ThirdLayer.PopulationTransfer
