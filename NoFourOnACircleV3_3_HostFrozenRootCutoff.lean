import NoFourOnACircleV3_3_HostPositiveCutoff
import NoFourOnACircleV3_3_HostSingleSlices
import NoFourOnACircleV3_3_HostFrozenReferenceCut
import NoFourOnACircleV3_3_HostPaperRecordEncoding

/-! # Full frozen-line second moment at a regular pair of roots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenSeed {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (p q : Site) (F : LineRecords.Record Site) :=
  frozenBase n b p F (freeKept ((HostTransfer.modelData E).model) n p b) (freeKept ((HostTransfer.modelData E).model) n q b)

theorem frozen_physical_tail {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (b : Direction)
    (hb : b∈((HostTransfer.modelData E).model).dirs) (x p q : Site) (px : aligned b x p=true)
    (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host) (F : LineRecords.Record Site)
    (ok : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F) (k : ℕ) :
    let J:=allSelectors (R n) (p,p) (q,q) b;let f:=fixedMean E (frozenSeed E b p q F)
    |rootTerm E b x F p q-truncatedSlices J k f|≤slice J k f:=by
  intro J f
  let m:=(HostTransfer.modelData E).model;let P:=frozenSeed E b p q F
  have alignedEq : aligned b x=aligned b p:=by
    funext z;apply Bool.eq_iff_iff.mpr;rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr px]
  have valid : supportedRecord ((grid n).filter (fun z=>aligned b p z=true)) F:=by rwa [←alignedEq]
  have pos (j : E.population.Ω) : 0≤eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P:=by
    have hist:=HostTransfer.physical_history E m rfl j
    have a:=free_kept_nonnegative E w lw p pg ph _ _ hist b
    have h:=free_kept_nonnegative E w lw q qg qh _ _ hist b
    simp only [P,frozenSeed,frozenBase,eval_times,eval_record _ _ _ b p hist.first hist.second (hist.line₁ p b hb) (hist.line₂ p b hb) F valid]
    split <;> simp only [one_mul,zero_mul] <;> first | exact mul_nonneg a h | exact le_rfl
  have used : J.map MergedRootLines.Selector.test=frozenSlots m b p q:=original_slots (p,p) (q,q) b m rfl
  have trueSum : rootTerm E b x F p q=
      ∑j∈(HostTransfer.atoms E),E.population.mass j*(eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P*
        noObstructions (grid n) m.heavy ((HostTransfer.first E) j) ((HostTransfer.second E) j) (J.map MergedRootLines.Selector.test)):=by
    rw [used];apply Finset.sum_congr rfl;intro j _
    have hist:=HostTransfer.physical_history E m rfl j
    have reb : actualRecord b x ((HostTransfer.first E) j) ((HostTransfer.second E) j)=actualRecord b p ((HostTransfer.first E) j) ((HostTransfer.second E) j):=by
      unfold actualRecord;rw [alignedEq]
    have sp:=frozen_pair_split hist p p q b hb F valid
    change _=eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P*noObstructions _ _ _ _ _ at sp
    change (if actualRecord b x ((HostTransfer.first E) j) ((HostTransfer.second E) j)=F then E.population.mass j*m.actual ((HostTransfer.first E) j) ((HostTransfer.second E) j) p*m.actual ((HostTransfer.first E) j) ((HostTransfer.second E) j) q else 0)=_
    rw [←sp,reb]
    split <;> ring
  rw [trueSum];exact positive_cutoff E P J k pos

theorem frozen_regular_from_orders {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (b : Direction)
    (hb : b∈((HostTransfer.modelData E).model).dirs) (x p q : Site) (F : LineRecords.Record Site)
    (hp : p∈frozenSites E b x) (hq : q∈frozenSites E b x)
    (ok : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F)
    (one : let J:=allSelectors (R n) (p,p) (q,q) b;let k:=truncationOrder n
      ∀T,T.Sublist J→T.length≤k→MergedRootLines.selectionCount k (SecondGeometry.directions (R n)).card*
      ((|fixedMean E (frozenSeed E b p q F) T-frozenRootPart E b x F p q*positiveProduct E T|:ℚ):ℝ)≤
        3*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F) :
    ((|rootTerm E b x F p q-formalRootTerm E b x F p q|:ℚ):ℝ)≤4*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F:=by
  let k:=truncationOrder n;let J:=allSelectors (R n) (p,p) (q,q) b;let g (s : Selector (R n)):=referenceSlot E s.test
  let f:=fixedMean E (frozenSeed E b p q F)
  let B:=frozenRootPart E b x F p q;let G:=realWidth c n;let den:=(n:ℝ)^recordSize F
  let XS:=jointSlots E p q b b
  have gf : J.map g=XS:=by
    have sl:=congrArg (List.map (referenceSlot E)) (original_slots (p,p) (q,q) b ((HostTransfer.modelData E).model) (r:=R n) rfl)
    simpa only [List.map_map,Function.comp_def] using sl
  have cap:=joint_slice_budget J _ k f (fun T=>B*(T.map g).prod) (3*G^(-21:ℝ)/den)
    (by dsimp [den,G,realWidth];positivity) (selector_count _ (p,p) (q,q) b) one
  rw [formal_slices,formal_trunc,gf] at cap
  have pm:=(mem_frozenSites E b x p).mp hp
  have qm:=(mem_frozenSites E b x q).mp hq
  have pg:=HostThird.site_grid (HostTransfer.modelData E) pm.1
  have qg:=HostThird.site_grid (HostTransfer.modelData E) qm.1
  have ph:=((HostThird.mem_sites _ _).mp pm.1).2
  have qh:=((HostThird.mem_sites _ _).mp qm.1).2
  have a:=frozen_physical_tail E w lw b hb x p q pm.2 pg qg ph qh F ok k
  have tails:=frozen_reference_tails E lw w b hb x F p q pm.1 qm.1
  have g₁:=tails.1
  have g₂:=tails.2.1
  let t:=((E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F:ℚ):ℝ)
  have size : 2*t≤G^(-21:ℝ)/den:=tails.2.2
  have z:=combine_discrepancy (M:=(rootTerm E b x F p q:ℝ)) (F:=(formalRootTerm E b x F p q:ℝ))
    (C:=(truncatedSlices J k f:ℝ)) (N:=(slice J k f:ℝ)) (D:=((B*Bonferroni.alternate XS k:ℚ):ℝ))
    (T:=((B*Bonferroni.elementary XS k:ℚ):ℝ)) (e:=0) (t:=t)
    (by simpa only [Rat.cast_abs,Rat.cast_sub,add_zero] using (Rat.cast_le (K:=ℝ)).mpr a)
    (by simpa only [Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr g₁)
    (by simpa only [Rat.cast_abs] using (Rat.cast_le (K:=ℝ)).mpr g₂) (by simpa only [zero_add] using size)
  rw [Rat.cast_abs,Rat.cast_sub];rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_abs,Rat.cast_sub] at cap
  apply z.trans ((add_le_add cap (le_refl _)).trans_eq ?_);dsimp only [G,den];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
