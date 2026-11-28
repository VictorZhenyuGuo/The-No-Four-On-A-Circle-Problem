import NoFourOnACircleV3_3_HostFrozenLaw

/-! # Exact independent reference and physical expansion of line records -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale HostRegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A missing label expands as one minus the sum of all possible marks. -/
def sign {ι : Type*} [DecidableEq ι] : Option ι→Option ι→ℚ
  | none,none => 1
  | none,some _ => -1
  | some _,none => 0
  | some i,some j => if i=j then 1 else 0

def occupancy {ι : Type*} [DecidableEq ι] (observed : Option ι) : Option ι→ℚ
  | none => 1
  | some i => if observed=some i then 1 else 0

theorem actual_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r obs : Option ι) :
    (∑s,sign r s*occupancy obs s)=(if r=obs then 1 else 0) := by
  cases r <;> cases obs <;> simp [Fintype.sum_option,sign,occupancy,eq_comm]

/-- The independent reference pays separately for both occurrences on its
formal diagonal. -/
def atom {n host d p} (α β H : ℚ) : Option (line n host d p)→Option (line n host d p)→ℚ
  | none,none => 1
  | some _,none => α/n
  | none,some _ => β/n
  | some x,some y => (α/n)*(β/n)*K n host H d x y

theorem sum_none {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Option ι→ℚ) :
    (∑s,sign none s*f s)=f none-∑i,f (some i) := by
  rw [Fintype.sum_option];simp only [sign,one_mul,neg_one_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem sum_some {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : Option ι→ℚ) :
    (∑s,sign (some i) s*f s)=f (some i) := by
  rw [Fintype.sum_option];simp [sign,ite_mul]

theorem independent_one {n host d p} (α β H : ℚ) (hp : 2<H) (x y : Option (line n host d p)) :
    (∑s,∑t,sign x s*sign y t*atom α β H s t)=density α β H x y/(n:ℚ)^size x y := by
  let N:ℚ:=Fintype.card (line n host d p)
  let a:=α/(n:ℚ)
  let b:=β/(n:ℚ)
  have sr (i : line n host d p) : (∑j : line n host d p,a*b*K n host H d i j)=a*b*N := by
    rw [←Finset.mul_sum,row H hp i]
  have sc (j : line n host d p) : (∑i : line n host d p,a*b*K n host H d i j)=a*b*N := by
    rw [←Finset.mul_sum,col H hp j]
  have rewriteSum (s : Option (line n host d p)) : (∑t,sign x s*sign y t*atom α β H s t)=sign x s*(∑t,sign y t*atom α β H s t) := by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro t _;ring
  simp_rw [rewriteSum]
  cases x with
  | none =>
    rw [sum_none]
    cases y with
    | none =>
      simp_rw [sum_none]
      rw [show size (none : Option (line n host d p)) none=0 from rfl,pow_zero]
      change 1-(∑_j : line n host d p,b)-(∑i : line n host d p,(a-(∑j : line n host d p,a*b*K n host H d i j)))=(1-a*N)*(1-b*N)/1
      simp only [sr,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,div_one,N];ring
    | some v =>
      simp_rw [sum_some]
      rw [show size none (some v)=1 from rfl,pow_one]
      change b-(∑i : line n host d p,a*b*K n host H d i v)=β*(1-a*N)/n
      rw [sc];dsimp only [b];ring
  | some u =>
    rw [sum_some]
    cases y with
    | none =>
      rw [sum_none]
      rw [show size (some u) none=1 from rfl,pow_one]
      change a-(∑j : line n host d p,a*b*K n host H d u j)=α*(1-b*N)/n
      rw [sr];dsimp only [a];ring
    | some v =>
      rw [sum_some]
      change (α/n)*(β/n)*K n host H d u v=α*β*K n host H d u v/(n:ℚ)^2
      rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two]

end
end NoFourCircle.HostFrozenLine
