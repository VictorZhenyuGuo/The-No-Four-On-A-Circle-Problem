import NoFourOnACircleV3_2_MovingTableWitness
import NoFourOnACircleV3_2_ChordProfiles
import NoFourOnACircleV3_2_TableRectangles

/-! # The inverse-grid-side saving for moving root queries on arbitrary parameter lines -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open JointPattern.History
open PaperScale FrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Any of the four endpoints of an equality of bisectors can lie on its
own separate grid line; the non-varying corners are set to their genuine
root or compulsory-mark values. -/
def movingProfiles (cells : Corner→Finset GridPoint) (holes : Finset Corner) (fixed : Corner→GridPoint) :=
  (Fintype.piFinset (fun s=>if s∈holes then cells s else {fixed s})).filter axisRelation

theorem moving_count (n : ℕ) (cells : Corner→Finset GridPoint) (holes : Finset Corner) (fixed : Corner→GridPoint)
    (non : holes.Nonempty) (short : ∀k∈holes,(cells k).card≤n) :
    (movingProfiles cells holes fixed).card≤n^(holes.card-1) := by
  obtain ⟨k,hk⟩:=non
  let pool (s : Corner):=if s∈holes then cells s else {fixed s}
  let origin : GridPoint:=⟨0,0⟩
  let box (s : Corner):=if s=k then ({origin}:Finset GridPoint) else pool s
  let project (x : Corner→GridPoint) s:=if s=k then origin else x s
  have cnt : (movingProfiles cells holes fixed).card≤(Fintype.piFinset box).card:=by
    apply Finset.card_le_card_of_injOn project
    · intro x hx;apply Fintype.mem_piFinset.mpr;intro s;by_cases eq:s=k
      · simp [project,box,eq]
      · simpa only [project,box,if_neg eq] using (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 s)
    · intro x hx y hy eq;apply missing_corner (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 k
      intro s hs;simpa [project,hs] using congrFun eq s
  apply cnt.trans;rw [Fintype.card_piFinset]
  have per s : (box s).card ≤ if s∈holes.erase k then n else 1:=by
    by_cases eq:s=k
    · subst s;simp [box]
    by_cases h:s∈holes
    · simpa [box,eq,pool,h] using short s h
    · simp [box,eq,pool,h]
  apply (Finset.prod_le_prod' (fun j (_:j∈(Finset.univ:Finset Corner))=>per j)).trans_eq
  rw [←Finset.prod_filter,Finset.prod_const,show Finset.univ.filter (fun s=>s∈holes.erase k)=holes.erase k by ext s;simp,Finset.card_erase_of_mem hk]

def marksOf (holes : Finset Corner) (x : Corner→GridPoint) :=holes.image (fun k=>loc (x k))

def unseenProfiles (cells : Corner→Finset GridPoint) (holes : Finset Corner) (fixed : Corner→GridPoint) (pins : Finset Site) :=
  (movingProfiles cells holes fixed).filter (fun x=>Set.InjOn (fun k=>loc (x k)) (holes:Set Corner) ∧ Disjoint pins (marksOf holes x))

theorem true_moving_profile {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (cells : Corner→Finset GridPoint)
    (holes : Finset Corner) (fixed : Corner→GridPoint) (pins : Finset Site) (non : holes.Nonempty)
    (short : ∀k∈holes,(cells k).card≤n) (cap : pins.card+holes.card≤(PaperScale.B n)^10001) :
    let M:=asExperiment E;let U:=2*W E.H;let X:=unseenProfiles cells holes fixed pins
    badMass M.atoms M.law.mass (oldUnion M) pins (fun j=>∃x∈X,Disjoint pins (marksOf holes x) ∧ marksOf holes x⊆oldUnion M j)≤
      4*(U/n)^pins.card*U^holes.card/n := by
  intro M U X
  have sz (x) (hx:x∈X) : (marksOf holes x).card=holes.card:=Finset.card_image_of_injOn (Finset.mem_filter.mp hx).2.1
  have card : X.card≤n^(holes.card-1):=(Finset.card_filter_le ..).trans (moving_count n cells holes fixed non short)
  have np : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have μ : E.α/n=E.μ:=by unfold Construction.α;field_simp
  have eps : εn n≤1:=zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1≤PaperScale.B n by have:=E.window.base;omega)) (by decide)
  have sp : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans E.slack.1
  have h:=LineExceptions.fresh_witness M.atoms M.law.mass (oldUnion M) (fun j _=>M.law.nonneg j) pins X (marksOf holes) holes.card sz 4 (U/n)
    (by norm_num) (by dsimp [U,W];positivity) (fun Z hz=>old_union_spread M E.α (εn n) ((PaperScale.B n)^10001) a.1 a.2 eps sp (μ.symm ▸E.firstLaw) Z (hz.trans cap) (hz.trans cap))
  have nn : 0≤U/n:=by dsimp [U,W];positivity
  apply h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card : (X.card:ℚ)≤(n:ℚ)^(holes.card-1)) (by positivity)) (pow_nonneg nn _)).trans_eq _)
  have z:0<holes.card:=Finset.card_pos.mpr non
  have cancel : (n:ℚ)^(holes.card-1)*(U/n)^holes.card=U^holes.card/n :=by
    have ex : (n:ℚ)^holes.card=(n:ℚ)^(holes.card-1)*n :=by conv_lhs => rw [show holes.card=holes.card-1+1 by omega,pow_succ]
    rw [div_pow,ex];field_simp
  calc _ =4*(U/n)^pins.card*((n:ℚ)^(holes.card-1)*(U/n)^holes.card):=by ring
       _ = _ :=by rw [cancel];ring

/-- Formal incidence cost for pin assignments made on the whole merged
root table. Each completion may have a different positive rectangle.
Overlaps are counted with their multiplicity, as required by an upper
bound after removing bad terms. -/
theorem formal_moving_profile {c n p q U V} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (cells : Corner→Finset GridPoint) (holes : Finset Corner) (fixed : Corner→GridPoint) (non : holes.Nonempty)
    (short : ∀k∈holes,(cells k).card≤n) (Y : Finset (Corner→GridPoint)) (sub : Y⊆movingProfiles cells holes fixed)
    (pin : (Corner→GridPoint)→@Table (R n) n p q U V) (s : ℕ)
    (rank : ∀x∈Y,(∑k,size (pin x k).1 (pin x k).2)=s+holes.card) :
    (∑x∈Y,∑F : Table n p q U V,if pinsHold (pin x) F then tableLaw (p:=p) (q:=q) (U:=U) (V:=V) E F else 0)≤
      (E.H/(n:ℚ))^s*E.H^holes.card/n := by
  have cY : Y.card≤n^(holes.card-1):=(Finset.card_le_card sub).trans (moving_count n cells holes fixed non short)
  have every (x) (hx:x∈Y) := (rectangle_upper E a b (pin x)).trans_eq (congrArg (fun k=>(E.H/(n:ℚ))^k) (rank x hx))
  apply (Finset.sum_le_sum every).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have nn : (0:ℚ)≤E.H/n:=div_nonneg (by linarith only [E.width]) (Nat.cast_nonneg n)
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast cY : (Y.card:ℚ)≤(n:ℚ)^(holes.card-1)) (pow_nonneg nn _)).trans_eq
  have z:0<holes.card:=Finset.card_pos.mpr non
  have np : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have cancel : (n:ℚ)^(holes.card-1)*(E.H/n)^holes.card=E.H^holes.card/n :=by
    have ex : (n:ℚ)^holes.card=(n:ℚ)^(holes.card-1)*n :=by conv_lhs => rw [show holes.card=holes.card-1+1 by omega,pow_succ]
    rw [div_pow,ex];field_simp
  rw [pow_add,mul_left_comm,cancel];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
