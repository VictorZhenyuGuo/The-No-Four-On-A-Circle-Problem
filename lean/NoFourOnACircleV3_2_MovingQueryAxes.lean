import NoFourOnACircleV3_2_FreeQueryAxes
import NoFourOnACircleV3_2_ChordExceptions

/-! # Mark-dependent bisectors and their small local witnesses -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoColourPopulation MomentVacancy PopulationTransfer FirstDirections FirstSource PaperScale
open TwoAxisRoots AxisVacancy RootTestGeometry JointPattern.Grid JointPattern.Codegree SecondGeometry
open JointPattern JointPattern.History SecondGraph RootTestVariance RowConditional
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The first endpoint is the new root, the second its prescribed or
variable partner.  Coincident query axes are taken only once. -/
def rootAxes (P : Finset Chord) : Finset Axis:=P.image (fun e=>ProbeGraph.axisOf e.1 e.2)

/-- If a mark-dependent query is already occupied by the prescribed
labels, either its root is itself an old mark, or its partner and the
two endpoints occupying its axis are three distinct old marks. -/
theorem moving_witness {n r} (I Q : List Site) (ok : PaperCompatible n r (markSet I) (markSet Q))
    (P : Finset Chord) (bad : ¬freeAxes n r I Q (rootAxes P).toList) :
    ∃e∈P,∃u∈I,∃v∈Q,u≠v ∧ ProbeGraph.axisOf e.1 e.2=ProbeGraph.axisOf u v ∧
      ((e.1=u ∨ e.1=v) ∨ (e.2≠u ∧ e.2≠v)) := by
  unfold freeAxes at bad
  push_neg at bad
  obtain ⟨v,hq,u,hi,_,a⟩:=bad
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hq)
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨e,he,eq⟩:=Finset.mem_image.mp (Finset.mem_toList.mp a)
  have neq : x≠y:=by
    intro h;subst y
    exact Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) hx))
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) hy))
  have ax : ProbeGraph.axisOf e.1 e.2=ProbeGraph.axisOf x y:=eq.trans (ProbeGraph.axis_symmetric y x)
  refine ⟨e,he,x,hx,y,hy,neq,ax,?_⟩
  by_cases z : e.2=x
  · exact Or.inl (Or.inr (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric e.2 e.1).trans (z ▸ax))))
  by_cases z' : e.2=y
  · exact Or.inl (Or.inl (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric e.2 e.1).trans (z' ▸eq))))
  exact Or.inr ⟨z,z'⟩

/-- After all other free scalar coordinates have been frozen, specifying
the geometric axis fixes the remaining reflected partner uniquely. No
transversality to its own parameter line is needed. -/
def completions {ω : Type*} (P : Finset ω) (Z : Finset Site) (p : ω→Site) (target : ω→Axis) : Finset (ω×Site) :=
  (P.product Z).filter (fun a=>ProbeGraph.axisOf (p a.1) a.2=target a.1)

theorem completion_count {ω : Type*} (P : Finset ω) (Z : Finset Site) (p : ω→Site) (target : ω→Axis) :
    (completions P Z p target).card≤P.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  · rintro ⟨w,z⟩ hw ⟨v,y⟩ hv eq
    change w=v at eq;subst v
    exact Prod.ext rfl (ProbeGraph.opposite_unique ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm))

/-- Bounds the complete actual witness with zero, one or two other
variable line sites. The queried partner supplies one extra probability
factor but no extra independent coordinate. The set of earlier marked
sites can include both fixed root partners. -/
theorem moving_axis_loss {c n ω} (E : Construction c n) (ai : 0≤E.α ∧ E.α≤1)
    (P : Finset ω) (Z : Finset Site) (p : ω→Site) (target : ω→Axis)
    (other : ω→Finset Site) (T : Finset Site) (k : ℕ)
    (size : ∀w∈P,(other w).card=k) (number : P.card≤n^k)
    (cut : T.card+(k+1)≤(B n)^10001) :
    let M:=asExperiment E
    let U:=2*W E.H
    let B:= (completions P Z p target).filter (fun a=>a.2∉other a.1)
    badMass M.atoms M.law.mass (oldUnion M) T
      (fun j=>∃a∈B,Disjoint T (insert a.2 (other a.1)) ∧ insert a.2 (other a.1)⊆oldUnion M j) ≤
      4*(U/n)^T.card*U^(k+1)/n := by
  intro M U B
  have card : B.card≤n^k:=((Finset.card_filter_le ..).trans (completion_count P Z p target)).trans number
  have cnt (a : ω×Site) (h : a∈B) : (insert a.2 (other a.1)).card=k+1 := by
    have old:=(Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp h).2,size a.1 (Finset.mem_product.mp (Finset.mem_filter.mp old).1).1]
  have np : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have μ : E.α/n=E.μ:=by unfold Construction.α;field_simp
  have eps : εn n≤1:=zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1≤PaperScale.B n by have:=E.window.base;omega)) (by decide)
  have sp : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans E.slack.1
  have h:=LineExceptions.fresh_witness M.atoms M.law.mass (oldUnion M) (fun j _=>M.law.nonneg j) T B
    (fun a=>insert a.2 (other a.1)) (k+1) cnt 4 (U/n) (by norm_num) (by dsimp [U,W];positivity)
    (fun X hx=>old_union_spread M E.α (εn n) ((PaperScale.B n)^10001) ai.1 ai.2 eps sp (μ.symm ▸E.firstLaw) X (hx.trans cut) (hx.trans cut))
  have non : 0≤U/n:=by dsimp [U,W];positivity
  apply h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card : (B.card:ℚ)≤(n:ℚ)^k) (by positivity)) (pow_nonneg non _)).trans_eq _)
  have cancel : (n:ℚ)^k*(U/n)^(k+1)=U^(k+1)/n:=by rw [div_pow,pow_succ (n:ℚ)];field_simp
  calc
    _ = 4*(U/n)^T.card*((n:ℚ)^k*(U/n)^(k+1)) := by ring
    _ = _ := by rw [cancel];ring

/-- At independent reference weights every endpoint occurrence is paid
separately, even if two coincide. Thus the identical projection
also controls the full reference exceptional sum. -/
theorem moving_formal_loss {ω} (n k : ℕ) (hn : 1≤n) (P : Finset ω) (Z : Finset Site)
    (p : ω→Site) (target : ω→Axis) (F : Finset (ω×Site)) (within : F⊆completions P Z p target)
    (card : P.card≤n^k) (w : ω×Site→ℚ) (K U : ℚ) (kp : 0≤K) (up : 0≤U)
    (each : ∀e∈F,|w e|≤K*(U/n)^(k+1)) :
    |∑e∈F,w e|≤K*U^(k+1)/n := by
  have pos : (0:ℚ)<n:=by exact_mod_cast hn
  have sz : (F.card:ℚ)≤(n:ℚ)^k:=by exact_mod_cast ((Finset.card_le_card within).trans (completion_count P Z p target)).trans card
  have bound:=(Finset.abs_sum_le_sum_abs w F).trans (Finset.sum_le_sum each)
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  apply bound.trans ((mul_le_mul_of_nonneg_right sz (by positivity)).trans_eq _)
  rw [div_pow,pow_succ (n:ℚ)];field_simp

/-- Coincident candidate bisectors at distinct roots require distinct
partners, so the two-root case costs one free scalar as well. -/
theorem double_query_distinct {p q z w : Site} (roots : p≠q)
    (eq : ProbeGraph.axisOf p z=ProbeGraph.axisOf q w) : z≠w := by
  rintro rfl
  exact roots (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric z p).trans (eq.trans (ProbeGraph.axis_symmetric q z))))

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
