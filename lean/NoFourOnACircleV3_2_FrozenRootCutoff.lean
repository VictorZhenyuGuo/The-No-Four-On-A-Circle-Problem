import NoFourOnACircleV3_2_PositiveCutoff
import NoFourOnACircleV3_2_SingleSlices
import NoFourOnACircleV3_2_FrozenPaperReference
import NoFourOnACircleV3_2_PaperRecordEncoding

/-! # Full frozen-line second moment at a regular pair of roots -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenSeed {c n} (E : Construction c n) (b : Direction) (p q : Site) (F : LineRecords.Record Site) :=
  frozenBase n b p F (freeKept (model E) n p b) (freeKept (model E) n q b)

theorem frozen_physical_tail {c n} (E : Construction c n) (w : MomentPaperWindow E) (b : Direction)
    (hb : b∈(model E).dirs) (x p q : Site) (px : aligned b x p=true)
    (pg : p∈grid n) (qg : q∈grid n) (F : LineRecords.Record Site)
    (ok : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F) (k : ℕ) :
    let J:=allSelectors (R n) (p,p) (q,q) b;let f:=fixedMean E (frozenSeed E b p q F)
    |rootTerm E b x F p q-truncatedSlices J k f|≤slice J k f:=by
  intro J f
  let X:=asExperiment E;let m:=model E;let P:=frozenSeed E b p q F
  have alignedEq : aligned b x=aligned b p:=by
    funext z;apply Bool.eq_iff_iff.mpr;rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr px]
  have valid : supportedRecord ((grid n).filter (fun z=>aligned b p z=true)) F:=by rwa [←alignedEq]
  have pos (j : X.law.Ω) : 0≤eval (X.first j) (X.second j) P:=by
    have hist:=physical_history X m rfl E.support j
    have a:=free_kept_nonnegative E w p pg _ _ hist b
    have h:=free_kept_nonnegative E w q qg _ _ hist b
    simp only [P,frozenSeed,frozenBase,eval_times,eval_record _ _ _ b p hist.first hist.second (hist.line₁ p b hb) (hist.line₂ p b hb) F valid]
    split <;> simp only [one_mul,zero_mul] <;> first | exact mul_nonneg a h | exact le_rfl
  have used : J.map Selector.test=frozenSlots m b p q:=original_slots (p,p) (q,q) b m rfl
  have trueSum : rootTerm E b x F p q=
      ∑j∈X.atoms,X.law.mass j*(eval (X.first j) (X.second j) P*
        noObstructions (grid n) m.heavy (X.first j) (X.second j) (J.map Selector.test)):=by
    rw [used];apply Finset.sum_congr rfl;intro j _
    have hist:=physical_history X m rfl E.support j
    have reb : actualRecord b x (X.first j) (X.second j)=actualRecord b p (X.first j) (X.second j):=by
      unfold actualRecord;rw [alignedEq]
    have sp:=frozen_pair_split hist p p q b hb F valid
    change _=eval (X.first j) (X.second j) P*noObstructions _ _ _ _ _ at sp
    change (if actualRecord b x (X.first j) (X.second j)=F then X.law.mass j*m.actual (X.first j) (X.second j) p*m.actual (X.first j) (X.second j) q else 0)=_
    rw [←sp,reb]
    split <;> ring
  rw [trueSum];exact positive_cutoff E P J k pos

theorem frozen_regular_from_orders {c n} (E : Construction c n) (w : MomentPaperWindow E) (b : Direction)
    (hb : b∈(model E).dirs) (x p q : Site) (F : LineRecords.Record Site)
    (hp : p∈(grid n).filter (fun y=>aligned b x y=true)) (hq : q∈(grid n).filter (fun y=>aligned b x y=true))
    (ok : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F)
    (one : let J:=allSelectors (R n) (p,p) (q,q) b;let k:=truncationOrder n
      ∀T,T.Sublist J→T.length≤k→selectionCount k (SecondGeometry.directions (R n)).card*
      ((|fixedMean E (frozenSeed E b p q F) T-frozenRootPart E b x F p q*positiveProduct E T|:ℚ):ℝ)≤
        3*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F) :
    ((|rootTerm E b x F p q-formalRootTerm E b x F p q|:ℚ):ℝ)≤4*(realWidth c n)^(-21:ℝ)/(n:ℝ)^recordSize F:=by
  let k:=truncationOrder n;let J:=allSelectors (R n) (p,p) (q,q) b;let g (s : Selector (R n)):=referenceSlot E s.test
  let f:=fixedMean E (frozenSeed E b p q F)
  let B:=frozenRootPart E b x F p q;let G:=realWidth c n;let den:=(n:ℝ)^recordSize F
  let XS:=jointSlots E p q b b
  have gf : J.map g=XS:=by
    have sl:=congrArg (List.map (referenceSlot E)) (original_slots (p,p) (q,q) b (model E) (r:=R n) rfl)
    simpa only [List.map_map,Function.comp_def] using sl
  have cap:=joint_slice_budget J _ k f (fun T=>B*(T.map g).prod) (3*G^(-21:ℝ)/den)
    (by dsimp [den,G,realWidth];positivity) (selector_count _ (p,p) (q,q) b) one
  rw [formal_slices,formal_trunc,gf] at cap
  have a:=frozen_physical_tail E w b hb x p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 F ok k
  have gate z : |1-(model E).occupancy z|≤1:=by have h:=w.trial z;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have g₁:=frozen_root_cut E w.first w.second gate b hb x F k p q hp hq
  have g₂:=frozen_root_next E w.first w.second gate b hb x F k p q hp hq
  let t:=((E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial)/(n:ℚ)^recordSize F:ℚ):ℝ)
  have size : 2*t≤G^(-21:ℝ)/den:=by
    have src : 0≤singleSourceBound c n k:=by unfold singleSourceBound;positivity
    have ref : refTailBound c n k≤G^(-21:ℝ):=(le_add_of_nonneg_left src).trans w.reserve
    have v:=div_le_div_of_nonneg_right ((frozen_ref_error E w.width k).trans ref) (show 0≤den by dsimp [den];positivity)
    dsimp [t];rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
    exact (mul_div_assoc ..).symm.le.trans v
  have z:=combine_discrepancy (M:=(rootTerm E b x F p q:ℝ)) (F:=(formalRootTerm E b x F p q:ℝ))
    (C:=(truncatedSlices J k f:ℝ)) (N:=(slice J k f:ℝ)) (D:=((B*Bonferroni.alternate XS k:ℚ):ℝ))
    (T:=((B*Bonferroni.elementary XS k:ℚ):ℝ)) (e:=0) (t:=t)
    (by simpa only [Rat.cast_abs,Rat.cast_sub,add_zero] using (Rat.cast_le (K:=ℝ)).mpr a)
    (by simpa only [Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr g₁)
    (by simpa only [Rat.cast_abs] using (Rat.cast_le (K:=ℝ)).mpr g₂) (by simpa only [zero_add] using size)
  rw [Rat.cast_abs,Rat.cast_sub];rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_abs,Rat.cast_sub] at cap
  apply z.trans ((add_le_add cap (le_refl _)).trans_eq ?_);dsimp only [G,den];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
