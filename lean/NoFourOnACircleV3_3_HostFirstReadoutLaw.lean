import NoFourOnACircleV3_3_HostSingleReadout
import NoFourOnACircleV3_3_HostReflectionDomain

/-! # Normalizing the point, reflected-axis and frozen-line first moments -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

theorem point_first_law {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (p : Site) (hp : p∈(HostTransfer.modelData E).sites) (i : Index (R n))
    (entry : SingleEntryLaw E p (direction (R n) i) .free 6) :
    |(pointMoment E p:ℝ)-((HostTransfer.modelData E).model.reference p .free:ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  have all:=single_moment_law E w lw p (HostThird.site_grid (HostTransfer.modelData E) hp) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp hp).2 (direction (R n) i) (List.get_mem ..) .free trivial 6 (by norm_num) entry
  have eq : singleMoment E p (direction (R n) i) .free=pointMoment E p:=by simp [singleMoment,pointMoment,RootCondition.event]
  rw [eq] at all
  have HH:=w.width.trans E.bandwidth.2
  apply le_trans _ (spend_reserve (G:=realWidth c n) (C:=7) (Real.exp_pos _) (by linarith only [HH]))
  simpa only [singleRef,conditionLift,RootCondition.size,pow_zero,div_one,show (6:ℝ)+1=7 by norm_num] using all

private theorem normalized_sum {ι : Type*} (A : Finset ι) (F P : ι→ℝ) (N C : ℝ)
    (hn : 0<N) (each : ∀i∈A,|F i-P i|≤C) :
    |(∑i∈A,F i)/N-(∑i∈A,P i)/N|≤(A.card:ℝ)*C/N:=by
  rw [←sub_div,abs_div,abs_of_pos hn,←Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum each).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))) hn.le

theorem axis_first_law {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (i : Index (R n)) (z : ℤ)
    (entries : ∀e∈reflectedSupport E (commonAxis i z),SingleEntryLaw E e.1 (direction (R n) i) (.old e.2) 6) :
    let b:=direction (R n) i;let a:=commonAxis i z
    |(axisFirstMoment E a:ℝ)-((((1-(HostTransfer.modelData E).model.occupancy a)*(HostTransfer.modelData E).model.axisReference b a):ℚ):ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  intro b a
  let A:=reflectedSupport E a
  let M:=fun (e : Chord)=>(singleMoment E e.1 b (.old e.2):ℝ)
  let D:=fun (e : Chord)=>(singleRef E e.1 b (.old e.2):ℝ)
  let G:=realWidth c n
  have g0 : 0<G:=Real.exp_pos _
  have nn : 0<(n:ℝ):=by exact_mod_cast E.positive
  have cap : (A.card:ℝ)≤(n:ℝ)^2:=by exact_mod_cast (Finset.card_le_card (reflected_grid E a)).trans ((pair_count (grid n) (HostTransfer.modelData E).model.heavy a).trans (grid_card n))
  have one e (mem : e∈A) : |M e-D e|≤7*G^(-21:ℝ)/(n:ℝ):=by
    have r:=single_moment_law E w lw e.1 (HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp ((mem_pairs ..).mp mem).1)) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp ((mem_pairs ..).mp mem).1)).2 b (List.get_mem ..) (.old e.2) trivial 6 (by norm_num) (entries e mem)
    simpa only [RootCondition.size,pow_one,show (6:ℝ)+1=7 by norm_num] using r
  have q:=normalized_sum A M D (n:ℝ) _ nn one
  have num:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (by positivity : 0≤7*G^(-21:ℝ)/(n:ℝ))) nn.le).trans_eq
    (show (n:ℝ)^2*(7*G^(-21:ℝ)/(n:ℝ))/(n:ℝ)=7*G^(-21:ℝ) by field_simp)
  have ref:=(axis_formal_readout E b a)
  have cut:=axis_actual_readout E b a
  change (∑e∈A,M e)/(n:ℝ)=_ at cut
  change (∑e∈reflectedAligned E b a,D e)/(n:ℝ)=_ at ref
  rw [←reflection_support E i z] at ref
  rw [←cut,←ref]
  have HH:=w.width.trans E.bandwidth.2
  exact (q.trans num).trans (spend_reserve g0 (by dsimp [G];linarith only [HH]))

private theorem old_of_mark {p x b : Site} {F : LineRecords.Record Site} {S T : List Site}
    (eqF : actualRecord b x S T=F) (hp : p∈frozenMarks F) : p∈S++T:=by
  have sr : unpackRecord (actualRecord b x S T)=(S.find? (aligned b x),T.find? (aligned b x)):=by
    unfold actualRecord;cases S.find? (aligned b x) <;> cases T.find? (aligned b x) <;> rfl
  rw [eqF] at sr
  rcases Finset.mem_union.mp hp with old|new
  · exact List.mem_append_left T (List.mem_of_find?_eq_some ((congrArg Prod.fst sr).symm.trans (Option.mem_toFinset.mp old)))
  · exact List.mem_append_right S (List.mem_of_find?_eq_some ((congrArg Prod.snd sr).symm.trans (Option.mem_toFinset.mp new)))

theorem marked_first_zero {c n host} (E : HostPopulation.Construction c n host) (p x b : Site) (F : LineRecords.Record Site)
    (hp : p∈frozenMarks F) : singleMoment E p b (.record x F)=0:=by
  unfold singleMoment
  apply Finset.sum_eq_zero
  intro j _
  by_cases yes : actualRecord b x (HostTransfer.first E j) (HostTransfer.second E j)=F
  · have old:=old_of_mark yes hp
    change E.population.mass j*(if actualRecord b x (HostTransfer.first E j) (HostTransfer.second E j)=F then _ else 0)=0
    rw [if_pos yes]
    unfold Model.actual weight;rw [if_pos (Or.inl old),mul_zero]
  · change E.population.mass j*(if actualRecord b x (HostTransfer.first E j) (HostTransfer.second E j)=F then _ else 0)=0
    rw [if_neg yes,mul_zero]

theorem frozen_first_law {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (i : Index (R n))
    (x : Site) (F : LineRecords.Record Site) (sup : supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter fun y=>aligned (direction (R n) i) x y=true) F)
    (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (entries : ∀p∈(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned (direction (R n) i) x y=true),
      p∉frozenMarks F → SingleEntryLaw E p (direction (R n) i) (.record x F) 6) :
    let b:=direction (R n) i
    |(lineFirstMoment E b x F:ℝ)-(((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F*(HostTransfer.modelData E).model.lineReference b x F:ℚ):ℝ)|≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F:=by
  intro b
  have fullSupport : supportedRecord ((grid n).filter fun y=>aligned b x y=true) F := ⟨fun z hz=>Finset.mem_filter.mpr ⟨HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.1 z hz)).1),(Finset.mem_filter.mp (sup.1 z hz)).2⟩,fun z hz=>Finset.mem_filter.mpr ⟨HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.2 z hz)).1),(Finset.mem_filter.mp (sup.2 z hz)).2⟩⟩
  let A:=(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)
  let mark:=frozenMarks F
  let M (p : Site):=(singleMoment E p b (.record x F):ℝ)
  let D (p : Site):=(singleRef E p b (.record x F):ℝ)
  let s:=recordSize F
  let G:=realWidth c n
  have g0 : 0<G:=Real.exp_pos _
  have nn : 0<(n:ℝ):=by exact_mod_cast E.positive
  have bh : b∈(HostTransfer.modelData E).model.dirs:=List.get_mem ..
  have gate a : |1-(HostTransfer.modelData E).model.occupancy a|≤1:=by have h:=w.trial a;change |1-(HostTransfer.modelData E).occupancy a|≤1;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have h100:=w.width.trans E.bandwidth.2
  let V:=7*G^(-21:ℝ)/(n:ℝ)^s
  let B:=(E.H:ℝ)^2600/(n:ℝ)^s
  have non : 0≤V:=by dsimp [V];positivity
  have bp : 0≤B:=by dsimp [B];positivity [show 0≤(E.H:ℝ) by linarith only [w.width]]
  have old (p) (pg : p∈(HostTransfer.modelData E).sites) (hm : p∈mark) : |M p-D p|≤B:=by
    dsimp only [M,D];rw [marked_first_zero E p x b F hm,Rat.cast_zero,zero_sub,abs_neg]
    have dens:=density_cap E w.first w.second b bh x F
    have ref:=HostThird.filtered_reference_cap (HostTransfer.modelData E) lw p pg (.fixed b F) (HostTransfer.modelData E).model.dirs (List.Sublist.refl _)
    change |(HostTransfer.modelData E).model.reference p (.fixed b F)|≤referenceCap E.H at ref
    have HH : 100≤E.H:=by exact_mod_cast w.width
    have power : referenceCap E.H≤E.H^528:=(by have q:=abs_nonneg ((HostTransfer.modelData E).model.reference p (.fixed b F));linarith only [q,ref] : referenceCap E.H≤2*referenceCap E.H).trans (referenceCap_power (by linarith only [HH]))
    have mon : E.H*referenceCap E.H≤E.H^2600:=calc
      _ ≤ E.H*E.H^528:=mul_le_mul_of_nonneg_left power (by linarith only [HH])
      _ = E.H^529:=(pow_succ' ..).symm
      _ ≤ _:=pow_le_pow_right₀ (by linarith only [HH]) (by decide)
    have bound : |singleRef E p b (.record x F)|≤E.H^2600/(n:ℚ)^s:=by
      change |(HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^s*(HostTransfer.modelData E).model.reference p (.fixed b F)|≤_
      rw [abs_mul,abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) s),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((mul_le_mul dens ref (abs_nonneg _) (by linarith only [HH])).trans mon) (by positivity)
    dsimp only [B];exact_mod_cast bound
  have each (p) (hp : p∈A) : |M p-D p|≤V+(if p∈mark then B else 0):=by
    by_cases bad : p∈mark
    · rw [if_pos bad];exact (old p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1) bad).trans (le_add_of_nonneg_left non)
    · rw [if_neg bad,add_zero]
      simpa only [RootCondition.size,show (6:ℝ)+1=7 by norm_num] using single_moment_law E w lw p (HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2 b bh (.record x F) fullSupport 6 (by norm_num) (entries p hp bad)
  have cost:=(Finset.abs_sum_le_sum_abs (fun p=>M p-D p) A).trans (Finset.sum_le_sum each)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at cost
  have cm : (A.filter (fun p=>p∈mark)).card≤2:=(Finset.card_le_card (fun p hp=>(Finset.mem_filter.mp hp).2)).trans (frozen_mark_count F)
  have cn : A.card≤n:=by
    have e : A=((HostTransfer.modelData E).model.line b x).toFinset:=by ext z;simp [A,Model.line,HostThird.Data.model]
    rw [e]
    exact (List.toFinset_card_le _).trans (HostThird.model_line_length (HostTransfer.modelData E) b x (HostThird.model_direction_nonzero (HostTransfer.modelData E) b bh))
  have est:=add_le_add (mul_le_mul_of_nonneg_right (show (A.card:ℝ)≤n by exact_mod_cast cn) non)
    (mul_le_mul_of_nonneg_right (show ((A.filter (fun p=>p∈mark)).card:ℝ)≤2 by exact_mod_cast cm) bp)
  have rest : 2*B/(n:ℝ)≤G^(-21:ℝ)/(n:ℝ)^s:=by
    have nnH : 0≤(E.H:ℝ):=by linarith only [w.width]
    have small:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤10) (pow_nonneg nnH 2600)) nn.le).trans omissions
    have two:=div_le_div_of_nonneg_right small (pow_nonneg nn.le s)
    dsimp only [B];convert two using 1;ring
  rw [←line_actual_readout,←line_formal_readout]
  change |(∑p∈A,M p)/(n:ℝ)-(∑p∈A,D p)/(n:ℝ)|≤_
  rw [←sub_div,abs_div,abs_of_pos nn]
  apply (div_le_div_of_nonneg_right (cost.trans est) nn.le).trans
  rw [add_div,mul_div_cancel_left₀ V nn.ne']
  have gain:=add_le_add (le_refl V) rest
  apply gain.trans
  dsimp only [V];rw [←add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg nn.le s)
  have paid:=spend_reserve (G:=G) (C:=8) g0 (by dsimp [G];linarith only [h100])
  linarith only [paid]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
