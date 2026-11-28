import NoFourOnACircleV3_2_ChordResidual
import NoFourOnACircleV3_2_LineExceptions

/-! # Extra heavy alignments between free line-record marks -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
open ThirdLayer.LineExceptions
noncomputable section
attribute [local instance] Classical.propDecidable

theorem full_witness_sum {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (U : Finset (∀k,Entry (r k))) (W : Finset (Finset ThirdLayer.Site)) {m : ℕ}
    (nz : ∀u∈U,coefficient r u≠0) (sites : ∀u∈U,∃w∈W,w⊆needed r u)
    (ord : ∀w∈W,((desired r)∪w).card=(desired r).card+m)
    (a0 : 0≤E.α) (a1 : E.α≤1) (cap : (desired r).card+m≤(B n)^10001) :
    ∑u∈U,|coefficient r u*trueEntry E r u| ≤ (4:ℚ)^Fintype.card ι*(W.card:ℚ)*
      (4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+m)) := by
  let rate:=4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+m)
  have positive u : 0≤trueEntry E r u:=Finset.sum_nonneg (fun o _=>mul_nonneg (E.population.nonneg o) (mul_nonneg (by unfold occurs;split <;> norm_num) (by unfold occurs;split <;> norm_num)))
  have branch (s : ι→Bool×Bool) : (∑u∈U.filter (fun u=>stamp r u=s),|coefficient r u*trueEntry E r u|) ≤ W.card*rate := by
    let V:=U.filter (fun u=>stamp r u=s)
    have p:=physical_record_witness E r hd V s (fun u hu=>(Finset.mem_filter.mp hu).2) (desired r)
      (fun u hu=>all_pinned r u (nz u (Finset.mem_filter.mp hu).1)) W (fun u hu=>sites u (Finset.mem_filter.mp hu).1)
      (fun u=>|coefficient r u|) 1 zero_le_one (fun u _=>by simpa using coefficient_bound r u) a0 a1 (fun w hw=>(ord w hw).le.trans cap)
    have nn : 0≤∑u∈V,|coefficient r u| * trueEntry E r u:=Finset.sum_nonneg (fun u _=>mul_nonneg (abs_nonneg _) (positive u))
    rw [abs_of_nonneg nn,one_mul] at p
    simp_rw [abs_mul,fun u=>abs_of_nonneg (positive u)]
    apply p.trans_eq
    calc _ = ∑_w∈W,rate := Finset.sum_congr rfl (fun w hw=>by rw [ord w hw])
         _ = _ := by simp
  have e:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.univ) (g:=stamp r) (fun _ _=>Finset.mem_univ _) (fun u=>|coefficient r u*trueEntry E r u|)
  rw [←e];exact (Finset.sum_le_sum (fun s _=>branch s)).trans_eq (by simp [Fintype.card_prod,rate,mul_assoc])

def carrier {n} (r : Demand n) (h : r.d.x≠0 ∨ r.d.y≠0) : Carrier :=
  ⟨loc r.p,loc r.d,fun e=>h.elim (fun hx=>hx (congrArg Prod.fst e)) (fun hy=>hy (congrArg Prod.snd e))⟩

def freeAlignments {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0)
    (i j : ι) (d : ThirdLayer.Direction) :=
  (pairs n (carrier (r i) (nz i)) (carrier (r j) (nz j)) d).filter (fun z=>Disjoint (desired r) {z.1,z.2})

def alignedTerms {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0)
    (i j : ι) (a b : Bool) (d : ThirdLayer.Direction) :=
  Finset.univ.filter (fun u : ∀k,Entry (r k)=>coefficient r u≠0 ∧ ¬regular r u ∧
    ∃z∈freeAlignments r nz i j d,point z.1∈markedSites a (u i) ∧ point z.2∈markedSites b (u j))

/-- In either label slot, including equal labels, an unintended nonidentical
alignment between two genuinely new distinct grid points saves one power of n.
All signs and all other line records have already been summed. -/
theorem actual_alignment_residual {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (i j : ι) (a b : Bool) (d : ThirdLayer.Direction)
    (proper' : proper (carrier (r i) (dirs_nonzero _ (hd i))) (carrier (r j) (dirs_nonzero _ (hd j))) d)
    (a0 : 0≤E.α) (a1 : E.α≤1) (cap : (desired r).card+2≤(B n)^10001) :
    ∑u∈alignedTerms r (fun k=>dirs_nonzero _ (hd k)) i j a b d,|coefficient r u*trueEntry E r u| ≤
      (4:ℚ)^Fintype.card ι*n*(4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+2)) := by
  let nz k:=dirs_nonzero _ (hd k)
  let Z:=freeAlignments r nz i j d
  let U:=alignedTerms r nz i j a b d
  let pair (z : ThirdLayer.Site×ThirdLayer.Site) : Finset ThirdLayer.Site:={z.1,z.2}
  let W:=Z.image pair
  have distinct (z) (hz : z∈Z) : z.1≠z.2:=(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
  have count : W.card≤n:=Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (alignment_count _ _ _ _ proper'))
  have sees (u : ∀k,Entry (r k)) (k) (t : Bool) (p : ThirdLayer.Site) (h : point p∈markedSites t (u k)) : p∈needed r u:=by
    apply (needed_iff r u _).mpr
    refine ⟨k,point p,?_,rfl⟩;cases t with
    | false=>exact List.mem_append_left _ h
    | true=>exact List.mem_append_right _ h
  have witness u (hu : u∈U) : ∃w∈W,w⊆needed r u:=by
    obtain ⟨z,hz,first,second⟩:=(Finset.mem_filter.mp hu).2.2.2
    refine ⟨pair z,Finset.mem_image_of_mem _ hz,?_⟩
    intro p h
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at h
    exact h.elim (fun e=>e ▸sees _ _ _ _ first) (fun e=>e ▸sees _ _ _ _ second)
  have card w (hw : w∈W) : ((desired r)∪w).card=(desired r).card+2:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hz).2]
    simp [Finset.card_pair (distinct z hz)]
  have b:=full_witness_sum E r hd U W (fun u hu=>(Finset.mem_filter.mp hu).2.1) witness card a0 a1 cap
  apply b.trans
  have hH : 0≤E.H:=by linarith [E.width]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by positivity))
  unfold SecondGraph.W;positivity

end
end NoFourCircle.FrozenLine
