import NoFourOnACircleV3_2_OuterTableMass
import NoFourOnACircleV3_2_SquareCosts

/-! # Compulsory old partners and the uniform two-root coefficient -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy SquareReference
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 12000

theorem hook_in_positive {r n p q U V} (h : @Hook r n p q U V) (F : Table n p q U V)
    (hit : isOld h F) : h.mark∈desired (demands n p q U V F) := by
  let i : Slots p q U V:=⟨_,h.member⟩
  let u:=markAt p q h.root U V h.i h.member h.mark h.board h.parallel
  have showIn (x : Option (carrier n p q U i.val)) (eq : x=some u) : point h.mark∈points x:=by rw [eq];simp [points,u,markAt]
  apply (needed_iff _ _ _).mpr
  refine ⟨i,point h.mark,?_,rfl⟩
  rcases hit with old|new
  · exact List.mem_append_left _ (showIn _ old)
  · exact List.mem_append_right _ (showIn _ new)

theorem forced_marks {r n e f U V} (he : @Forced r n e.1 f.1 U V e) (hf : Forced n e.1 f.1 U V f)
    (m : Model) (u v : Direction→Bool) (F : Table n e.1 f.1 U V) (ne : twoRootCoefficient he hf m u v F≠0) :
    ({e.2,f.2}:Finset Site)⊆desired (demands n e.1 f.1 U V F) := by
  have one : isOld he.partner F:=by by_contra h;simp [twoRootCoefficient,Forced.prefactor,h] at ne
  have two : isOld hf.partner F:=by by_contra h;simp [twoRootCoefficient,Forced.prefactor,h] at ne
  exact Finset.insert_subset (hook_in_positive _ F one) (Finset.singleton_subset_iff.mpr (hook_in_positive _ F two))

def outerRootCap (H : ℚ) := ((2:ℚ)^512)^2*(9*H)^10

theorem full_coefficient_bound {c n e f U V} (E : Construction c n)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (he : @Forced (R n) n e.1 f.1 U V e)
    (hf : Forced n e.1 f.1 U V f) (d : Direction) (F : Table n e.1 f.1 U V) :
    |twoRootCoefficient he hf (model E) (keepForced d) (keepForced d) F|≤outerRootCap E.H := by
  let M:=model E
  let D:=indexes (R n) (keepForced d)
  have pos : (1:ℚ)≤9*E.H :=by linarith only [E.width]
  have line (x : Site) (L : List (Index (R n))) : |lineResponse M F x L|≤(9*E.H)^L.length := by
    induction L with
    | nil=>simp [lineResponse,Nibble.product]
    | cons i L ih=>
      change |M.response _ _ _ false none*lineResponse M F x L|≤_
      rw [abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul (square_response E α β ..).2 ih (abs_nonneg _) (zero_le_one.trans pos)
  have kept (x : Site) : |lineResponse M F x D|≤(9*E.H)^5:=(line x D).trans (pow_le_pow_right₀ pos (kept_index_count _ _))
  have pre {x : Chord} (h : Forced n e.1 f.1 U V x) : |h.prefactor M F|≤2^512 :=by
    unfold Forced.prefactor
    split_ifs <;> simp only [mul_one,mul_zero,abs_zero] <;> first | exact square_denominator E α β x.1 h.point₁ | positivity
  unfold twoRootCoefficient
  rw [abs_mul,abs_mul,abs_mul]
  have pre2:=mul_le_mul (pre he) (pre hf) (abs_nonneg _) (by positivity)
  have pack:=mul_le_mul pre2 (mul_le_mul (kept e.1) (kept f.1) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  simpa only [outerRootCap,sq,mul_assoc,←pow_add] using pack

/-- The actual weighted signed contribution from any set of full positive
records carrying a witness. Compulsory sites are charged automatically,
once if the roots are identical and twice otherwise. -/
theorem reflected_table_witness {c n e f U V} (E : Construction c n)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (he : @Forced (R n) n e.1 f.1 U V e)
    (hf : Forced n e.1 f.1 U V f) (d : Direction) (T : List (Selector (R n)))
    (covered : ∀s∈T,key s.root s.i∈merged e.1 f.1 U V)
    (bad : Finset (Table n e.1 f.1 U V)) (Wit : Finset (Finset Site))
    (hit : ∀F∈bad,∃w∈Wit,w⊆desired (demands n e.1 f.1 U V F))
    (ord : ∀w∈Wit,(({e.2,f.2}:Finset Site)∪w).card≤(B n)^10001) :
    let keep:=keepForced d
    |∑F∈bad,twoRootCoefficient he hf (model E) keep keep F*signedLeaves F
        (recordVacancy E (demands n e.1 f.1 U V F)) T (twoRootAxes e f keep keep F)|≤
      outerRootCap E.H*∑w∈Wit,4*(2*SecondGraph.W E.H/(n:ℚ))^(({e.2,f.2}:Finset Site)∪w).card := by
  intro keep
  apply positive_table_witness E (model E) rfl e.1 f.1 U V T covered bad _ _ _ (by unfold outerRootCap;positivity)
    (fun F _=>full_coefficient_bound E α β he hf d F) _ Wit _ α ord
  intro F hF nz
  obtain ⟨w,hw,sub⟩:=hit F hF
  exact ⟨w,hw,Finset.union_subset (forced_marks he hf (model E) keep keep F nz) sub⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
