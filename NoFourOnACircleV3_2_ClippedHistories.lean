import NoFourOnACircleV3_2_SecondSampler

/-! # Conditioning on the old partner in the clipping tests

An occupied-record or bisector test may have up to n possible partners
on a heavy line. Disjointness of their inclusion events gives a total
cost of one Chebyshev bound for the entire line.
-/
namespace NoFourCircle.OldHistoryClipping
open RootTestVariance

private theorem sum_le {α} (xs : List α) (f g : α→ℚ) (h : ∀x∈xs, f x≤g x) :
    sumF xs f ≤ sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact add_le_add (h x (by simp)) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

private theorem sum_scalar {α} (xs : List α) (f : α→ℚ) (c : ℚ) :
    sumF xs (fun a=>c*f a)=c*sumF xs f := by
  induction xs with
  | nil => simp [sumF]
  | cons a xs ih =>
    change _+sumF xs _=c*(_+sumF xs _)
    rw [ih,mul_add]

private theorem sum_filter {α} (xs : List α) (keep : α→Bool) (f : α→ℚ) :
    sumF (xs.filter keep) f=sumF xs (fun x=>if keep x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : keep x <;> simp [hx,sumF] at ih ⊢ <;> exact ih

theorem mean_le {α} (L : FiniteLaw α) (f g : List α→ℚ) (h : ∀x∈L.outcomes,f x≤g x) :
    mean L f≤mean L g := sum_le _ _ _ (fun x hx=>mul_le_mul_of_nonneg_left (h x hx) (L.nonnegative _ hx))

private theorem mean_scalar {α} (L : FiniteLaw α) (f : List α→ℚ) (c : ℚ) :
    mean L (fun x=>c*f x)=c*mean L f := by
  unfold mean
  rw [←sum_scalar]
  apply congrArg
  funext x
  ring

private theorem sum_plus {α} (xs : List α) (f g : α→ℚ) :
    sumF xs (fun x=>f x+g x)=sumF xs f+sumF xs g := by
  induction xs with
  | nil => simp [sumF]
  | cons a xs ih =>
    change _+sumF xs _=(_+sumF xs _)+(_+sumF xs _)
    rw [ih];ring

private theorem mean_sum {α β} (L : FiniteLaw α) (js : List β) (f : β→List α→ℚ) :
    mean L (fun x=>sumF js (fun j=>f j x))=sumF js (fun j=>mean L (f j)) := by
  induction js with
  | nil => simp [mean,sumF]
  | cons j js ih =>
    change sumF L.outcomes (fun x=>L.mass x*(f j x+sumF js (fun i=>f i x)))=mean L (f j)+_
    simp only [mul_add]
    rw [sum_plus]
    exact congrArg (fun q=>mean L (f j)+q) ih

def held {α} [DecidableEq α] (J o : List α) := J.all (fun e=>decide (e∈o))

/-- Multiply a conditional expectation by its prior to recover the
unnormalized mass restricted to the specified old sites. -/
theorem restrict_mean {α} [DecidableEq α] (L : FiniteLaw α) (J : List α)
    (f : List α→ℚ) (h : 0 < inclusion L J) :
    mean L (fun x=>occurs J x*f x)=inclusion L J*mean (conditionalLaw L J h) f := by
  let P := inclusion L J
  change _=P*sumF (L.outcomes.filter (held J)) (fun x=>((1/P)*L.mass x)*f x)
  rw [←sum_scalar,sum_filter]
  unfold mean
  apply congrArg
  funext x
  unfold occurs
  change L.mass x*((if held J x then 1 else 0)*f x)=
    if held J x then P*((1/P*L.mass x)*f x) else 0
  by_cases key : held J x=true
  · simp only [key,if_true,one_mul]
    have pn : P ≠ 0 := h.ne'
    field_simp
  · simp [key]

private theorem occurs_union {α} [DecidableEq α] (I J x : List α) :
    occurs (joinSupports I J) x=occurs I x*occurs J x := by
  have eq : held (joinSupports I J) x = (held I x && held J x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [held,List.all_eq_true,decide_eq_true_eq,Bool.and_eq_true]
    constructor
    · intro h
      refine ⟨fun a ai=>h a (List.mem_append_left _ ai),?_⟩
      intro a aj
      by_cases ai : a∈I
      · exact h a (List.mem_append_left _ ai)
      · exact h a (List.mem_append_right _ (List.mem_filter.mpr ⟨aj,decide_eq_true ai⟩))
    · rintro ⟨hi,hj⟩ a ha
      rcases List.mem_append.mp ha with i|j
      · exact hi a i
      · exact hj a (List.mem_filter.mp j).1
  change (if held (joinSupports I J) x then (1:ℚ) else 0)=
    (if held I x then 1 else 0)*(if held J x then 1 else 0)
  rw [eq]
  cases held I x <;> cases held J x <;> norm_num

theorem joint_prior {α} [DecidableEq α] (L : FiniteLaw α) (I J : List α)
    (ip : 0 < inclusion L I) (jp : 0 < inclusion (conditionalLaw L I ip) J) :
    0 < inclusion L (joinSupports I J) := by
  rw [conditional_inclusion] at jp
  exact (div_pos_iff_of_pos_right ip).mp jp

theorem nested_mean {α} [DecidableEq α] (L : FiniteLaw α) (I J : List α)
    (ip : 0 < inclusion L I) (jp : 0 < inclusion (conditionalLaw L I ip) J) (f : List α→ℚ) :
    mean (conditionalLaw (conditionalLaw L I ip) J jp) f =
      mean (conditionalLaw L (joinSupports I J) (joint_prior L I J ip jp)) f := by
  let M := conditionalLaw L I ip
  have a := restrict_mean L I (fun o=>occurs J o*f o) ip
  have b := restrict_mean M J f jp
  have c := restrict_mean L (joinSupports I J) f (joint_prior L I J ip jp)
  rw [show conditionalLaw L I ip=M from rfl,b] at a
  have eq : (fun o=>occurs I o*(occurs J o*f o))=(fun o=>occurs (joinSupports I J) o*f o) := by
    funext o; rw [occurs_union,mul_assoc]
  rw [eq,c,←mul_assoc,show inclusion M J=inclusion L (joinSupports I J)/inclusion L I from
    conditional_inclusion L I J ip,mul_div_cancel₀ _ ip.ne'] at a
  exact (mul_left_cancel₀ (joint_prior L I J ip jp).ne' a).symm

private theorem single_le_sum {α} (xs : List α) (f : α→ℚ) (nn : ∀x∈xs,0≤f x)
    (x : α) (hx : x∈xs) : f x≤sumF xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have rest : 0≤sumF ys f := by
      have ht := sum_le ys (fun _=>0) f (fun j hj=>nn j (List.mem_cons_of_mem _ hj))
      simpa [sumF] using ht
    rcases List.mem_cons.mp hx with e|hy
    · subst x;change f y≤f y+sumF ys f;linarith
    · change f x≤f y+sumF ys f;linarith only [nn y (by simp),ih (fun j hj=>nn j (List.mem_cons_of_mem _ hj)) hy]

private theorem local_bound {α} [DecidableEq α] (L : FiniteLaw α) (J : List α)
    (f : List α→ℚ) (c gap V : ℚ) (gp : 0<gap)
    (variance : ∀h:0 < inclusion L J,mean (conditionalLaw L J h) (fun x=>(f x-c)^2)≤V) :
    mean L (fun x=>occurs J x*(if c+gap≤f x then 1 else 0)) ≤ inclusion L J*(V/gap^2) := by
  let P := inclusion L J
  have onn (x : List α) : 0≤occurs J x := by unfold occurs;split <;> norm_num
  have nn (x : List α) (hx : x∈L.outcomes) : 0≤L.mass x*occurs J x := mul_nonneg (L.nonnegative x hx) (onn x)
  have P0 : 0≤P := by
    have ht := sum_le L.outcomes (fun _=>0) _ nn
    simpa [P,inclusion,mean,sumF] using ht
  by_cases hp : 0<P
  · rw [restrict_mean L J _ hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [le_div_iff₀ (sq_pos_of_pos gp),mul_comm,←mean_scalar]
    apply le_trans _ (variance hp)
    apply mean_le
    intro x _
    split
    · next he => nlinarith [mul_nonneg (show 0≤f x-c-gap by linarith) (show 0≤f x-c+gap by linarith)]
    · simpa using sq_nonneg (f x-c)
  · have zero : P=0 := le_antisymm (le_of_not_gt hp) P0
    have atmost : mean L (fun x=>occurs J x*(if c+gap≤f x then 1 else 0))≤P := by
      apply mean_le
      intro x _
      split <;> simp [onn]
    change _≤P*(V/gap^2)
    rw [zero,zero_mul]
    exact atmost.trans zero.le

/-- Each eligible partner has its own conditional signed-test variance.
When the old set realizes at most one member of the family, the union
has the same upper bound V/gap², independent of the number of partners.
The empty-record case uses the single empty support. -/
theorem family_clipping {α β} [DecidableEq α] (L : FiniteLaw α) (js : List β)
    (support : β→List α) (X : β→List α→ℚ) (center : β→ℚ) (gap V : ℚ)
    (gp : 0<gap) (vp : 0≤V)
    (exclusive : ∀o∈L.outcomes, sumF js (fun j=>occurs (support j) o)≤1)
    (variance : ∀j∈js,∀h:0 < inclusion L (support j),
      mean (conditionalLaw L (support j) h) (fun x=>(X j x-center j)^2)≤V) :
    mean L (fun o=>if js.any (fun j=>held (support j) o && decide (center j+gap≤X j o)) then 1 else 0)
      ≤ V/gap^2 := by
  let hits := fun j o=>occurs (support j) o*(if center j+gap≤X j o then (1:ℚ) else 0)
  have nn (j o) : 0≤hits j o := by dsimp [hits,occurs];split <;> split <;> norm_num
  have un := mean_le L (fun o=>if js.any (fun j=>held (support j) o && decide (center j+gap≤X j o)) then 1 else 0) (fun o=>sumF js (fun j=>hits j o)) (by
    intro o _
    dsimp only
    split
    · next any =>
        obtain ⟨j,hj,ev⟩ := List.any_eq_true.mp any
        have info := Bool.and_eq_true_iff.mp ev
        have eq : hits j o=1 := by
          dsimp [hits,occurs]
          change (if held (support j) o then (1:ℚ) else 0)*(if _ then 1 else 0)=1
          simp [info.1,of_decide_eq_true info.2]
        rw [←eq]
        exact single_le_sum _ _ (fun j _=>nn j o) j hj
    · have lo := sum_le js (fun _=>0) (fun j=>hits j o) (fun j _=>nn j o)
      simpa [sumF] using lo)
  rw [mean_sum] at un
  have summed := sum_le js _ (fun j=>inclusion L (support j)*(V/gap^2))
    (fun j hj=>local_bound L _ (X j) (center j) gap V gp (variance j hj))
  have norm : mean L (fun _=>1)=1 := by simpa [mean,sumF] using L.normalized
  have priors : sumF js (fun j=>inclusion L (support j))≤1 := by
    change sumF js (fun j=>mean L (fun o=>occurs (support j) o))≤1
    rw [←mean_sum,←norm]
    exact mean_le L _ _ exclusive
  have b := mul_le_mul_of_nonneg_left priors (div_nonneg vp (sq_nonneg gap))
  rw [←sum_scalar,mul_one] at b
  have exactFactor : sumF js (fun j=>inclusion L (support j)*(V/gap^2))≤V/gap^2 := by
    simpa only [mul_comm (V/gap^2)] using b
  exact un.trans (summed.trans exactFactor)

theorem mean_plus {α} (L : FiniteLaw α) (f g : List α→ℚ) :
    mean L (fun o=>f o+g o)=mean L f+mean L g := by
  unfold mean
  simp only [mul_add]
  apply sum_plus

private theorem mean_const {α} (L : FiniteLaw α) (a : ℚ) : mean L (fun _=>a)=a := by
  have expr := mean_scalar L (fun _=>1) a
  have one : mean L (fun _=>1)=1 := by simpa [mean,sumF] using L.normalized
  simpa only [mul_one,one] using expr

/-- Conditional joint inclusion after averaging the old histories. Here
w is the independent thinning mass (the product of U/W), v the true
secondary selection probability, b the matching intensity to power |Q|.
Bad old histories force zero output. The loss of their entire weight
and the subsequent within-history thinning failures are charged separately. -/
theorem joint_old_law {α} [DecidableEq α] (L : FiniteLaw α) (I : List α)
    (prior : 0 < inclusion L I) (good : List α→Bool) (w v : List α→ℚ)
    (b ε η δ : ℚ) (bp : 0≤b) (ep : 0≤ε ∧ ε≤1) (et : 0≤η)
    (weight : ∀o∈(conditionalLaw L I prior).outcomes,0≤w o ∧ w o≤1)
    (bad : mean (conditionalLaw L I prior) (fun o=>if good o then 0 else 1)≤δ)
    (step : ∀o∈(conditionalLaw L I prior).outcomes,
      if good o then (1-ε)*b*(w o-η)≤v o ∧ v o≤(1+ε)*b*w o else v o=0) :
    let J := mean L (fun o=>occurs I o*v o)
    let Z := mean L (fun o=>occurs I o*w o)
    (1-ε)*b*(Z-inclusion L I*(η+δ))≤J ∧ J≤(1+ε)*b*Z := by
  let M := conditionalLaw L I prior
  let lost := fun o=>if good o then (0:ℚ) else 1
  let lo := (1-ε)*b
  let hi := (1+ε)*b
  have lp : 0≤lo := mul_nonneg (sub_nonneg.mpr ep.2) bp
  have hp : 0≤hi := mul_nonneg (by linarith [ep.1]) bp
  have pt (o : List α) (mem : o∈M.outcomes) :
      lo*(w o-η-lost o)≤v o ∧ v o≤hi*w o := by
    have h := step o mem
    have wk := weight o mem
    cases key : good o with
    | true => simpa [lo,hi,lost,key] using h
    | false =>
      have hz : v o=0 := by simpa [key] using h
      rw [hz]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos lp (by simp [lost,key];linarith [wk.2]),mul_nonneg hp wk.1⟩
  have l := mean_le M (fun o=>lo*(w o-η-lost o)) v (fun o h=>(pt o h).1)
  have u := mean_le M v (fun o=>hi*w o) (fun o h=>(pt o h).2)
  rw [mean_scalar] at l u
  have lin : mean M (fun o=>w o-η-lost o)=mean M w-η-mean M lost := by
    have eq (o) : w o-η-lost o=w o+((-η)+(-1)*lost o) := by ring
    simp only [eq,mean_plus,mean_const,mean_scalar]
    ring
  rw [lin] at l
  have bound := (mul_le_mul_of_nonneg_left
    (show mean M w-(η+δ)≤mean M w-η-mean M lost by linarith) lp).trans l
  rw [restrict_mean L I v prior,restrict_mean L I w prior]
  have L' := mul_le_mul_of_nonneg_left bound prior.le
  have U' := mul_le_mul_of_nonneg_left u prior.le
  change lo*(inclusion L I*mean M w-inclusion L I*(η+δ))≤ inclusion L I*mean M v ∧
    inclusion L I*mean M v≤hi*(inclusion L I*mean M w)
  constructor <;> linarith only [L',U']

end NoFourCircle.OldHistoryClipping
