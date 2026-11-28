import NoFourOnACircleV3_2_LineExceptions
import NoFourOnACircleV3_2_OldSpread

/-! # A signed comparison for exceptional line configurations

The estimate sums over all exceptional parameter choices with multiplicity.
The integrand on the remaining axes may depend on the whole actual history. -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open JointPattern JointPattern.History PopulationTransfer RootTestVariance FirstSource
open PaperScale FirstDirections SecondGraph RowConditional
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The prescribed sites T and the new sites have already been identified.
Coefficients can carry all bounded occupancy and vacancy tests left undone. -/
def signedChoices {Ω ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (T : Finset Site) (U : Finset ι) (mark : ι→Finset Site) (coeff : ι→Ω→ℚ) : ℚ :=
  ∑i∈U,if Disjoint T (mark i) then ∑o∈out,w o*event (M o) (T∪mark i)*coeff i o else 0

theorem signed_choices {Ω ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (U : Finset ι) (mark : ι→Finset Site)
    (coeff : ι→Ω→ℚ) (K : ℚ) (kp : 0≤K) (bounded : ∀i∈U,∀o∈out,|coeff i o|≤K)
    (k : ℕ) (sz : ∀i∈U,(mark i).card=k) (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+k→marginal out w M X≤C*s^X.card) :
    |signedChoices out w M T U mark coeff|≤(U.card:ℚ)*(C*s^T.card*s^k*K) := by
  unfold signedChoices
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑_∈U,C*s^T.card*s^k*K := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases free : Disjoint T (mark i)
      · rw [if_pos free]
        have order : (T∪mark i).card=T.card+k := (Finset.card_union_of_disjoint free).trans (congrArg (T.card+·) (sz i hi))
        have me:=spread _ order.le
        rw [order,pow_add] at me
        apply (Finset.abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑o∈out,w o*event (M o) (T∪mark i)*K := by
            apply Finset.sum_le_sum
            intro o ho
            have pos : 0≤w o*event (M o) (T∪mark i):=mul_nonneg (wp o ho) (by unfold event;split <;> norm_num)
            rw [abs_mul,abs_of_nonneg pos]
            exact mul_le_mul_of_nonneg_left (bounded i hi o ho) pos
          _ = marginal out w M (T∪mark i)*K := by simp only [marginal,Finset.sum_mul]
          _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right me kp
      · rw [if_neg free,abs_zero];positivity
    _ = _ := by simp

/-- A nonconstant equation saves one power of n on the reference scale,
including for a signed sum in the actual two-stage law. -/
theorem actual_signed_choices {n : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ)
    (ap : 0≤α) (a1 : α≤1) (ep : ε≤1) (hs : 0≤E.threshold)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (T : Finset Site) {ι : Type*} (U : Finset ι) (mark : ι→Finset Site)
    (coeff : ι→E.law.Ω→ℚ) (K : ℚ) (kp : 0≤K) (bounded : ∀i∈U,∀o∈E.atoms,|coeff i o|≤K)
    (k : ℕ) (sz : ∀i∈U,(mark i).card=k+1) (count : U.card≤n^k)
    (small : T.card+(k+1)≤cap) (rank : T.card+(k+1)≤(B n)^10001) :
    |signedChoices E.atoms E.law.mass (oldUnion E) T U mark coeff| ≤
      (4*((2*W E.height)/n)^T.card)*K*(2*W E.height)^(k+1)/n := by
  have nn : (0:ℚ)<n := by exact_mod_cast (show 0<n from E.nonempty)
  have H0 : 0≤E.height := le_trans (by norm_num) E.height_pos.le
  have W0 : 0≤W E.height := by unfold W;positivity
  have h:=signed_choices E.atoms E.law.mass (oldUnion E) (fun o _=>E.law.nonneg o) T U mark coeff K kp bounded (k+1) sz 4
    (2*W E.height/n) (by norm_num) (by positivity) (fun X lim=>old_union_spread E α ε cap ap a1 ep hs law X (lim.trans small) (lim.trans rank))
  apply h.trans
  calc
    _ ≤ (n:ℚ)^k*(4*((2*W E.height)/n)^T.card*((2*W E.height)/n)^(k+1)*K) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = _ := by simp only [div_pow];rw [show (n:ℚ)^(k+1)=(n:ℚ)^k*n from pow_succ ..];field_simp

end
end NoFourCircle.ThirdLayer.LineExceptions
