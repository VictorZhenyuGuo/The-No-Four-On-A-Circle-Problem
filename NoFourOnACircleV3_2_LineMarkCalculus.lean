import NoFourOnACircleV3_2_TableReferenceMass

/-! # Weighted and unweighted one-mark sums in the complete two-label law -/
namespace NoFourCircle.LineMarkCalculus
open LineRecords
open scoped BigOperators
noncomputable section

def marks {ι} (f : ι→ℚ) : Record ι→ℚ
  | .empty=>0 | .first u | .second u=>f u | .both u v=>f u+f v

section
variable {ι : Type} [DecidableEq ι] (xs : List ι) (nd : xs.Nodup)
include nd

theorem avg_fin (f : ι→ℚ) : average xs f=(∑v∈xs.toFinset,f v)/(xs.length:ℚ) := by rw [List.sum_toFinset f nd];rfl

theorem avg_congr {f g:ι→ℚ} (eq:∀u∈xs,f u=g u):average xs f=average xs g:=by
  rw [avg_fin xs nd,avg_fin xs nd,Finset.sum_congr rfl (fun v hv=>eq v (List.mem_toFinset.mp hv))]

theorem avg_mono {f g:ι→ℚ} (le':∀u∈xs,f u≤g u):average xs f≤average xs g:=by
  rw [avg_fin xs nd,avg_fin xs nd];exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v hv=>le' v (List.mem_toFinset.mp hv))) (by positivity)

theorem avg_add (f g:ι→ℚ):average xs (fun v=>f v+g v)=average xs f+average xs g:=by simp only [avg_fin xs nd,Finset.sum_add_distrib,add_div]

theorem avg_scale (a:ℚ) (f:ι→ℚ):average xs (fun v=>a*f v)=a*average xs f:=by simp only [avg_fin xs nd,←Finset.mul_sum,mul_div_assoc]

private theorem avg_swap (f : ι→ι→ℚ) : average xs (fun u=>average xs (f u))=average xs (fun v=>average xs (fun u=>f u v)):=by
  simp only [avg_fin xs nd,div_eq_mul_inv,←Finset.sum_mul];rw [Finset.sum_comm]

theorem expect_mono (a b : ℚ) (K:ι→ι→ℚ) (ap:0≤a ∧ a≤1) (bp:0≤b ∧ b≤1) (pos:∀u∈xs,∀v∈xs,0≤K u v)
    {f g : Record ι→ℚ} (empty:f .empty≤g .empty) (one:∀u∈xs,f (.first u)≤g (.first u) ∧ f (.second u)≤g (.second u))
    (both:∀u∈xs,∀v∈xs,f (.both u v)≤g (.both u v)) : expectation xs a b K f≤expectation xs a b K g :=by
  have ar:=sub_nonneg.mpr ap.2;have br:=sub_nonneg.mpr bp.2
  unfold expectation
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left empty (mul_nonneg ar br))
    (mul_le_mul_of_nonneg_left (avg_mono xs nd (fun u hu=>(one u hu).1)) (mul_nonneg ap.1 br)))
    (mul_le_mul_of_nonneg_left (avg_mono xs nd (fun u hu=>(one u hu).2)) (mul_nonneg bp.1 ar)))
    (mul_le_mul_of_nonneg_left (avg_mono xs nd (fun u hu=>avg_mono xs nd (fun v hv=>mul_le_mul_of_nonneg_left (both u hu v hv) (pos u hu v hv)))) (mul_nonneg ap.1 bp.1))

theorem expect_add (a b : ℚ) (K:ι→ι→ℚ) (f g:Record ι→ℚ) : expectation xs a b K (fun r=>f r+g r)=expectation xs a b K f+expectation xs a b K g:=by
  unfold expectation;simp only [mul_add,avg_add xs nd];ring

theorem expect_scale (a b c : ℚ) (K:ι→ι→ℚ) (f:Record ι→ℚ) : expectation xs a b K (fun r=>c*f r)=c*expectation xs a b K f:=by
  unfold expectation;simp_rw [show ∀u v,K u v*(c*f (.both u v))=c*(K u v*f (.both u v)) from by intros;ring,avg_scale xs nd];ring

/-- After weighting a record by its mean activity, each mark can be charged
at its actual conditional law, including a possible coincidence of the labels. -/
theorem palm (a b : ℚ) (K:ι→ι→ℚ) (k w:ι→ℚ) (sym:∀u∈xs,∀v∈xs,K u v=K v u) :
    expectation xs a b K (fun r=>response k r*marks w r)=
    a*average xs (fun u=>w u*forced xs b K k u)+b*average xs (fun v=>w v*forced xs a K k v) :=by
  let A (u v:ι):=K u v*((k u+k v)/2)
  have one (u v:ι):K u v*((k u+k v)/2*(w u+w v))=w u*A u v+w v*A u v:=by dsimp [A];ring
  have swap : average xs (fun u=>average xs (fun v=>w v*A u v))=average xs (fun v=>w v*average xs (A v)):=by
    rw [avg_swap xs nd];apply avg_congr xs nd;intro v hv;rw [←avg_scale xs nd];apply avg_congr xs nd;intro u hu;unfold A;rw [sym u hu v hv,add_comm (k u)]
  have pull (z) : average xs (fun u=>w u*forced xs z K k u)=
      (1-z)*average xs (fun u=>k u*w u)+z*average xs (fun u=>w u*average xs (A u)):=by
    rw [←avg_scale xs nd,←avg_scale xs nd,←avg_add xs nd];apply avg_congr xs nd;intro u _;unfold forced;ring
  unfold expectation;simp only [marks,response,mul_zero,one,avg_add xs nd,avg_scale xs nd,swap,pull];ring

theorem marginal (a b : ℚ) (K:ι→ι→ℚ) (w:ι→ℚ) (rows:∀u∈xs,average xs (K u)=1) (cols:∀v∈xs,average xs (fun u=>K u v)=1) :
    expectation xs a b K (marks w)=(a+b)*average xs w :=by
  have left : average xs (fun u=>average xs (fun v=>K u v*w u))=average xs w :=by
    apply avg_congr xs nd;intro u hu;simp_rw [mul_comm _ (w u)];rw [avg_scale xs nd,rows u hu,mul_one]
  have right : average xs (fun u=>average xs (fun v=>K u v*w v))=average xs w :=by
    rw [avg_swap xs nd];apply avg_congr xs nd;intro v hv;simp_rw [mul_comm _ (w v)];rw [avg_scale xs nd,cols v hv,mul_one]
  unfold expectation;simp only [marks,mul_zero,mul_add,avg_add xs nd,left,right];ring

end
end
end NoFourCircle.LineMarkCalculus
