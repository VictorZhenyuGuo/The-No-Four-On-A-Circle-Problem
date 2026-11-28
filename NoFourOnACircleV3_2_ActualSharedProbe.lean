import NoFourOnACircleV3_2_PopulationTransfer
import NoFourOnACircleV3_2_AxisVacancy
/-! # The actual shared-axis two-root calculation in the sampled population -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots PaperScale SecondGraph SourceMatching RootTestVariance RowConditional
open FirstSource FirstDirections FirstLineGraph RootTestGeometry JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def angleSet (n : ℕ) : Finset Direction := (inventory (R n)).toFinset
def commonAxis {n : ℕ} (i : SecondGraph.Dir (R n)) (c : ℤ) :=
  PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) c

theorem grid_point {n : ℕ} {u : ThirdLayer.Site} (h : u∈grid n) : point u∈squarePoints n := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp h
  obtain ⟨i,hi,ei⟩:=Finset.mem_image.mp a
  obtain ⟨j,hj,ej⟩:=Finset.mem_image.mp b
  rw [squarePoints,mem_rectanglePoints_iff]
  change 0≤u.1 ∧ u.1<(n:ℤ) ∧ 0≤u.2 ∧ u.2<(n:ℤ)
  have ir:=Finset.mem_range.mp hi;have jr:=Finset.mem_range.mp hj
  change (i:ℤ)=u.1 at ei;change (j:ℤ)=u.2 at ej
  omega

theorem first_legal_root {n : ℕ} (I : Finset ThirdLayer.Site) (ib : I⊆grid n)
    (hit : ∀p∈I,∀q∈I,p≠q→¬SharedProbe.near (angleSet n) p q) :
    gridOK n (dirs (R n)) (I.toList.map point)=true := by
  apply (PaperPattern.as_ok ..).mp
  constructor
  · intro x hx;obtain ⟨u,hu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (grid_point (ib (Finset.mem_toList.mp hu)))
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    rintro ⟨_,d,hd,parallel'⟩
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hd)
    exact hit u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv) (fun eq=>ne (congrArg point eq))
      (Or.inr ⟨e,List.mem_toFinset.mpr he,decide_eq_true parallel'⟩)

private theorem included_abs {n : ℕ} (E : Experiment n) (μ ε : ℚ) (cap : ℕ)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) μ ε cap) (I : Finset ThirdLayer.Site)
    (ic : I.card≤cap) (ib : I⊆grid n) (Hit : ∀p∈I,∀q∈I,p≠q→¬SharedProbe.near (angleSet n) p q) :
    |SharedProbe.prob E.atoms E.law.mass E.first E.second I ∅-μ^I.card|≤ε*μ^I.card := by
  let P:=I.toList.map point
  have len : P.length=I.card := by simp [P]
  have ok:=law P (I.nodup_toList.map point_inj) (len ▸ ic)
  rw [if_pos (first_legal_root I ib Hit)] at ok
  simp only [reference,len] at ok
  rw [first_probability,abs_le]
  constructor <;> linarith only [ok.1,ok.2]

theorem first_two {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ) (two : 2≤cap)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (u : ThirdLayer.Site) (ug : u∈grid n) (v : ThirdLayer.Site) (vg : v∈grid n) (uv : ¬SharedProbe.near (angleSet n) u v) :
    |SharedProbe.prob E.atoms E.law.mass E.first E.second {u,v} ∅-(α/n)^2|≤(ε*α^2)/(n:ℚ)^2 := by
  let I : Finset ThirdLayer.Site:={u,v}
  have neq : u≠v:=fun e=>uv (Or.inl e)
  have card : I.card=2 := by simp [I,neq]
  have incl : I⊆grid n := by intro p hp;rcases Finset.mem_insert.mp hp with rfl|h;exact ug;exact Finset.mem_singleton.mp h ▸ vg
  have hits (p) (hp : p∈I) (q) (hq : q∈I) (ne : p≠q) : ¬SharedProbe.near (angleSet n) p q := by
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact (ne rfl).elim
    · exact uv
    · rintro (e|⟨d,hd,g⟩)
      · exact ne e
      · apply uv;refine Or.inr ⟨d,hd,?_⟩
        simp only [aligned,decide_eq_true_eq] at g ⊢; linarith only [g]
    · exact (ne rfl).elim
  have e:=included_abs E (α/n) ε cap law I (card ▸ two) incl hits
  rw [card,div_pow] at e
  simpa only [div_pow,mul_div_assoc] using e

theorem coarse_first {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ) (αp : 0≤α) (α1 : α≤1) (ε1 : ε≤1)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (I : Finset ThirdLayer.Site) (ic : I.card≤cap) :
    inclusion E.prior (I.toList.map point) ≤ 2/(n:ℚ)^I.card := by
  let P:=I.toList.map point
  have len : P.length=I.card := by simp [P]
  have ok:=law P (I.nodup_toList.map point_inj) (len ▸ ic)
  by_cases legal : gridOK n (dirs (R n)) P=true
  · rw [if_pos legal] at ok
    have base : (α/(n:ℚ))^I.card≤(1/(n:ℚ))^I.card := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right α1 (by positivity)) _
    have cap' := (ok.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ε1] : 1+ε≤2) (by
      unfold reference; positivity)))
    rw [reference,len] at cap'
    exact cap'.trans ((mul_le_mul_of_nonneg_left base (by norm_num)).trans_eq (by rw [div_pow,one_pow];ring))
  · rw [if_neg legal] at ok
    change inclusion E.prior P≤_
    rw [ok];positivity

theorem axis_uniqueness {n : ℕ} (E : Experiment n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true)
    (i : SecondGraph.Dir (R n)) (c : ℤ) (j : E.law.Ω) :
    ∀e∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i c),
    ∀f∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i c),
      e.1∈E.first j→e.2∈E.second j→f.1∈E.first j→f.2∈E.second j→e=f := by
  let o:=E.prior.outcomes.get j.1
  let M:=oldSites n o
  let ys:=(TwoColourPopulation.layer E.window E.nonempty M E.height E.threshold E.height_pos E.degree_lo E.degree_hi).outcome j.2
  let ℓ:=point (direction (R n) i)
  have good:= (PaperPattern.as_ok n (dirs (R n)) o).mpr (support _ (List.get_mem ..))
  have image :=old_sites_image o (fun x h=>List.mem_toFinset.mp (good.1 (List.mem_toFinset.mpr h)))
  have uniq:=MomentVacancy.at_most_one M o image good ys
    (MomentVacancy.layer_matches E.window E.nonempty M E.height E.threshold E.height_pos E.degree_lo E.degree_hi j.2) i c
  let pairs:=reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i c)
  have inHit (e : Chord) (he : e∈pairs) (old : e.1∈E.first j) (new : e.2∈E.second j) :
      (point e.1,point e.2)∈MomentVacancy.hits (o,ys.map label) (AxisAssignments.pairs n ℓ c).toFinset := by
    have h:= (mem_pairs _ _ _ _).1 he
    obtain ⟨p,hp,e₁⟩:=List.mem_map.mp old
    obtain ⟨q,hq,e₂⟩:=List.mem_map.mp new
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((MomentVacancy.pair_character i c _ _ (grid_point h.1)
      (grid_point h.2.1)).mpr ⟨fun e'=>h.2.2.1 (point_inj e'.symm),h.2.2.2.2⟩),?_,?_⟩
    · have eq : p=point e.1 := congrArg point e₁;exact eq ▸ hp
    · have eq : q=point e.2 := congrArg point e₂;exact eq ▸ hq
  intro e he f hf ep eq fp fq
  have id:=Finset.card_le_one.mp uniq _ (inHit e he ep eq) _ (inHit f hf fp fq)
  exact Prod.ext (point_inj (congrArg Prod.fst id)) (point_inj (congrArg Prod.snd id))

private theorem coarse_joint {n : ℕ} (E : Experiment n) (α ε U : ℚ) (cap : ℕ) (three : 3≤cap)
    (hs : 0≤E.threshold) (αp : 0≤α) (α1 : α≤1) (ε1 : ε≤1) (u1 : 1≤U) (big : 4*W E.height≤U)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (I : Finset ThirdLayer.Site) (w : ThirdLayer.Site) (ic : I.card≤3) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I {w} ≤ (U/n)^(I.card+1) := by
  by_cases onboard : w∈grid n
  · obtain ⟨a,b⟩:=Finset.mem_product.mp onboard
    obtain ⟨i,hi,ei⟩:=Finset.mem_image.mp a
    obtain ⟨j,hj,ej⟩:=Finset.mem_image.mp b
    let v : Fin n×Fin n:=(⟨i,Finset.mem_range.mp hi⟩,⟨j,Finset.mem_range.mp hj⟩)
    let p : FirstLineGraph.Site n:=finProdFinEquiv v
    have pw : coordinates p=w:=by simpa only [coordinates,p,Equiv.symm_apply_apply,v] using Prod.ext ei ej
    have bs : 0<B n := by have := E.window.base;omega
    have pp : 0<(B n)^10001 := pow_pos bs 10001
    have top : [p].length≤(B n)^10001 := Nat.succ_le_of_lt pp
    have l := spread_from_first E hs I [p] (by simp) (by simp) top
    have k:=coarse_first E α ε cap αp α1 ε1 law I (ic.trans three)
    have h0 : 0≤W E.height/n := div_nonneg (by dsimp [W];positivity) (Nat.cast_nonneg _)
    simp only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,
      List.length_cons,List.length_nil,Nat.zero_add,pow_one,pw] at l
    have inc := l.trans (mul_le_mul_of_nonneg_right k (mul_nonneg (by norm_num) h0))
    have rate : 4*W E.height≤U^(I.card+1) := big.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ u1 (by omega : 1≤I.card+1))
    exact inc.trans (le_trans (le_of_eq (by rw [pow_succ];ring : (2/(n:ℚ)^I.card)*(2*(W E.height/n))=(4*W E.height)/(n:ℚ)^(I.card+1)))
      ((div_le_div_of_nonneg_right rate (by positivity)).trans_eq (div_pow ..).symm))
  · rw [all_joint_probabilities,conditionalCylinder,if_neg (fun h=>onboard (h (Finset.mem_singleton_self w)))]
    positivity

def defect {n : ℕ} (E : Experiment n) (α β : ℚ) (ker : ThirdLayer.Site→ThirdLayer.Site→ℚ)
    (I : Finset ThirdLayer.Site) (w : ThirdLayer.Site) : ℚ :=
  |conditionalCylinder E I {w}-(α/n)^I.card*(β/n)*I.prod (fun p=>ker p w)| * (n:ℚ)^(I.card+1)

def defectValues {n : ℕ} (E : Experiment n) (α β ε : ℚ) (ker : ThirdLayer.Site→ThirdLayer.Site→ℚ) : Finset ℚ :=
  insert (ε*α^2) ((((grid n).powerset ×ˢ grid n).filter
    (fun q=>q.1.card≤3 ∧ SharedProbe.Compatible (angleSet n) q.1 q.2)).image (fun q=>defect E α β ker q.1 q.2))

/-- A finite maximum of explicit, conditional, at-most-four-site defects.
The first entry is the established first-layer two-point error. -/
def fourSiteError {n : ℕ} (E : Experiment n) (α β ε : ℚ) (ker : ThirdLayer.Site→ThirdLayer.Site→ℚ) :=
  (defectValues E α β ε ker).max' (Finset.insert_nonempty _ _)

theorem four_site_error_le {n : ℕ} (E : Experiment n) (α β ε δ : ℚ) (ker : ThirdLayer.Site→ThirdLayer.Site→ℚ)
    (first : ε*α^2≤δ)
    (pin : ∀I⊆grid n,∀w∈grid n,I.card≤3 →SharedProbe.Compatible (angleSet n) I w→defect E α β ker I w≤δ) :
    fourSiteError E α β ε ker≤δ := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact first
  · obtain ⟨⟨I,w⟩,hm,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨mem,a,b⟩:=Finset.mem_filter.mp hm
    obtain ⟨ig,wg⟩:=Finset.mem_product.mp mem
    exact pin _ (Finset.mem_powerset.mp ig) _ wg a b

/-- Actual two-root comparison for two first-layer forced partners and one
shared vacancy. Its only finite-pattern error is the explicit maximum over
compatible old pins; the old marginal, spread, disjointness, and geometric
support are all derived from the concrete two-colour sampler. -/
theorem actual_two_partner_vacancy {n : ℕ} (E : Experiment n) (α β ε U : ℚ) (cap : ℕ) (three : 3≤cap)
    (hs : 0≤E.threshold) (αp : 0≤α ∧ α≤1) (βp : 0≤β ∧ β≤1) (εp : 0≤ε ∧ ε≤1)
    (u1 : 1≤U) (ub : 4*W E.height≤U)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true)
    (ker : ThirdLayer.Site→ThirdLayer.Site→ℚ) (bound : ∀p q,0≤ker p q ∧ ker p q≤U)
    (ordinary : ∀p q,¬SharedProbe.near (angleSet n) p q→ker p q=1)
    (i : SecondGraph.Dir (R n)) (c : ℤ) :
    let a:=commonAxis i c
    let hb:=MomentVacancy.heavyB (R n)
    let A:=reflectedPairs (grid n) hb a
    let expected:=(α/n)^2*(1-SharedProbe.referenceOccupancy n hb a α β ker)
    retained (angleSet n) A (fun e f=>|SharedProbe.observed E.atoms E.law.mass E.first E.second hb a e.2 f.2-expected|)/(n:ℚ)^2 ≤
      2*fourSiteError E α β ε ker+(24+16*((angleSet n).card:ℚ))*U^4/n := by
  dsimp only
  have np : 0<n:=E.nonempty
  have nr : (0:ℚ)<n:=by exact_mod_cast np
  let δ:=fourSiteError E α β ε ker
  have first : ε*α^2≤δ := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have δ0 : 0≤δ := le_trans (mul_nonneg εp.1 (sq_nonneg _)) first
  have D : SharedProbe.PatternData E.atoms E.law.mass E.first E.second (angleSet n) n α β U δ ker := by
    refine ⟨fun j _=>E.law.nonneg j,labels_disjoint E,bound,ordinary,?_,?_,coarse_joint E α ε U cap three hs αp.1 αp.2 εp.2 u1 ub law⟩
    · intro x hx y hy notNear
      exact (first_two E α ε cap (by omega) law x hx y hy notNear).trans (div_le_div_of_nonneg_right first (sq_nonneg _))
    · intro I w ig wg degree compatible
      rw [all_joint_probabilities]
      apply (le_div_iff₀ (pow_pos nr _)).2
      change defect E α β ker I w≤δ
      apply Finset.le_max'
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(I,w),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ig,wg⟩,degree,compatible⟩,rfl⟩
  have nz (d : Direction) (dm : d∈angleSet n) : d≠(0,0) := by
    have inList : point d∈dirs (R n):=List.mem_map.mpr ⟨d,List.mem_toFinset.mp dm,rfl⟩
    have h:=FirstSource.dirs_nonzero _ inList
    rintro rfl; exact h.elim (fun x=>x rfl) (fun y=>y rfl)
  have oldon (o) (ho : o∈E.prior.outcomes) (p) (hp : p∈o) : p∈squarePoints n :=
    List.mem_toFinset.mp (((PaperPattern.as_ok n _ o).mpr (support o ho)).1 (List.mem_toFinset.mpr hp))
  exact SharedProbe.regular_two_partner_vacancy _ _ _ _ n np _ nz _ _ α β U δ αp βp u1 ker D δ0
    (fun j _=>first_in_grid E oldon j) (fun j _=>second_in_grid E j) (fun j _=>axis_uniqueness E support i c j)

end
end NoFourCircle.ThirdLayer.PopulationTransfer
