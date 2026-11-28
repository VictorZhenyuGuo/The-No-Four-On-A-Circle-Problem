import NoFourOnACircleV3_2_CrossingProfiles

/-! # Unintended equal bisectors of two disjoint free line chords -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev ChordPair := (GridPoint×GridPoint)×(GridPoint×GridPoint)

def chordSites (z : ChordPair) : Finset ThirdLayer.Site := {loc z.1.1,loc z.1.2,loc z.2.1,loc z.2.2}

def chordPairs {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) :=
  let L:=line n (r i).d (r i).p
  let M:=line n (r j).d (r j).p
  (((L ×ˢ L) ×ˢ (M ×ˢ M))).filter (fun z=>(chordSites z).card=4 ∧ Disjoint (desired r) (chordSites z) ∧
    ProbeGraph.axisOf (loc z.1.1) (loc z.1.2)=ProbeGraph.axisOf (loc z.2.1) (loc z.2.2))

def chosenChord {n} {r : Demand n} (u : Entry r) (p : GridPoint×GridPoint) := p.1∈points u.1 ∧ p.2∈points u.2

def chordTerms {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) :=
  Finset.univ.filter (fun u : ∀k,Entry (r k)=>coefficient r u≠0 ∧ ¬regular r u ∧
    ∃z∈chordPairs r i j,chosenChord (u i) z.1 ∧ chosenChord (u j) z.2)

theorem chord_count {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) : (chordPairs r i j).card≤n^3 := by
  let L:=line n (r i).d (r i).p;let M:=line n (r j).d (r j).p
  have cover (z) (h : z∈chordPairs r i j) :=Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have proj : (chordPairs r i j).card≤((L ×ˢ L) ×ˢ M).card := by
    apply Finset.card_le_card_of_injOn (fun z : ChordPair=>(z.1,z.2.1))
    · intro z hz;exact Finset.mem_product.mpr ⟨(cover z hz).1,(Finset.mem_product.mp (cover z hz).2).1⟩
    · intro x hx y hy eq
      have first:=congrArg Prod.fst eq;have z:=congrArg Prod.snd eq
      change x.1=y.1 at first;change x.2.1=y.2.1 at z
      have a:=(Finset.mem_filter.mp hx).2.2.2;have b:=(Finset.mem_filter.mp hy).2.2.2
      rw [first,z] at a
      have last:=ProbeGraph.opposite_unique (a.symm.trans b)
      exact Prod.ext first (Prod.ext z (congrArg point last))
  have bound k : (line n (r k).d (r k).p).card≤n := (List.toFinset_card_le _).trans (line_choice_count _ _ (nz k))
  apply proj.trans;rw [Finset.card_product,Finset.card_product,pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (bound i) (bound i)) (bound j)

/-- Four distinct sites, in addition to T, are paid by the physical sampler.
Fixing three of the endpoints determines the fourth. The sum includes all
choices on every other line and every missing-label sign branch. -/
theorem actual_chord_residual {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (i j : ι) (a0 : 0≤E.α) (a1 : E.α≤1)
    (order : (desired r).card+4≤(B n)^10001) :
    ∑u∈chordTerms r i j,|coefficient r u*trueEntry E r u| ≤ (4:ℚ)^Fintype.card ι*(n:ℚ)^3*
      (4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+4)) := by
  let T:=desired r
  let U:=chordTerms r i j
  let W:=(chordPairs r i j).image chordSites
  let rate:=4*(2*SecondGraph.W E.H/(n:ℚ))^(T.card+4)
  have r0 : 0≤rate:=by
    have h : 0≤E.H:=by linarith [E.width]
    dsimp only [rate,SecondGraph.W];positivity
  have ord w (hw : w∈W) : (T∪w).card=T.card+4 := by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hz).2.2.1,(Finset.mem_filter.mp hz).2.1]
  have cardW : W.card≤n^3:=Finset.card_image_le.trans (chord_count r i j (fun k=>dirs_nonzero _ (hd k)))
  have sites (u) (hu : u∈U) : ∃w∈W,w⊆needed r u := by
    obtain ⟨z,hz,one,two⟩:=(Finset.mem_filter.mp hu).2.2.2
    refine ⟨chordSites z,Finset.mem_image_of_mem _ hz,?_⟩
    have first k p (h : p∈points (u k).1) : loc p∈needed r u:=(needed_iff r u _).mpr ⟨k,p,List.mem_append_left _ h,rfl⟩
    have second k p (h : p∈points (u k).2) : loc p∈needed r u:=(needed_iff r u _).mpr ⟨k,p,List.mem_append_right _ h,rfl⟩
    intro x hx;simp only [chordSites,Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun h=>h ▸first _ _ one.1) (fun h=>h.elim (fun e=>e ▸second _ _ one.2) (fun e=>e.elim (fun v=>v ▸first _ _ two.1) (fun v=>v ▸second _ _ two.2)))
  have positive u : 0≤trueEntry E r u:=Finset.sum_nonneg (fun o _=>mul_nonneg (E.population.nonneg o) (mul_nonneg (by unfold occurs;split <;> norm_num) (by unfold occurs;split <;> norm_num)))
  have branch (s : ι→Bool×Bool) : (∑u∈U.filter (fun u=>stamp r u=s),|coefficient r u*trueEntry E r u|) ≤ (n:ℚ)^3*rate := by
    let V:=U.filter (fun u=>stamp r u=s)
    have p:=physical_record_witness E r hd V s (fun u hu=>(Finset.mem_filter.mp hu).2) T
      (fun u hu=>all_pinned r u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1) W (fun u hu=>sites u (Finset.mem_filter.mp hu).1)
      (fun u=>|coefficient r u|) 1 zero_le_one (fun u _=>by simpa using coefficient_bound r u) a0 a1 (fun w hw=>(ord w hw).le.trans order)
    have nn : 0≤∑u∈V,|coefficient r u| * trueEntry E r u:=Finset.sum_nonneg (fun u _=>mul_nonneg (abs_nonneg _) (positive u))
    rw [abs_of_nonneg nn,one_mul] at p
    simp_rw [abs_mul,fun u=>abs_of_nonneg (positive u)]
    apply p.trans
    have eq : (∑w∈W,4*(2*SecondGraph.W E.H/(n:ℚ))^(T∪w).card)=W.card*rate :=by
      calc _ = ∑_w∈W,rate := Finset.sum_congr rfl (fun w hw=>by rw [ord w hw])
           _ = _ := by simp
    rw [eq];exact mul_le_mul_of_nonneg_right (by exact_mod_cast cardW) r0
  have e:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.univ) (g:=stamp r) (fun _ _=>Finset.mem_univ _) (fun u=>|coefficient r u*trueEntry E r u|)
  rw [←e];exact (Finset.sum_le_sum (fun s _=>branch s)).trans_eq (by simp [Fintype.card_prod,rate,T,mul_assoc])

end
end NoFourCircle.FrozenLine
