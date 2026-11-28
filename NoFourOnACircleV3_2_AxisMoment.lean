import NoFourOnACircleV3_2_JointSupport

namespace NoFourCircle.MomentVacancy
open FirstDirections FirstSource SecondGraph SecondGeometry TwoColourPopulation
open RootTestGeometry RootTestVariance AxisAssignments JointPattern.Grid RowConditional SourceMatching PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem swap_pair {n r : ℕ} (i : Dir r) (c : ℤ) {a : RootPair}
    (m : a∈pairs n (point (direction r i)) c) : a.swap∈pairs n (point (direction r i)) c := by
  obtain ⟨p,u⟩:=a
  have h:=ReflectionCount.pair_mem m
  have ax:=(pair_character i c p u h.1 h.2.1).mp m
  exact (pair_character i c u p h.2.1 h.1).mpr ⟨ax.1.symm,(ProbeGraph.axis_symmetric ..).trans ax.2⟩

def density (n : ℕ) (H : ℚ) (d : GridPoint) (c : ℤ) : ℚ :=
  sumF (pairs n d c) (SecondAxisClipping.own n H d)/(n:ℚ)^2

theorem total_singletons {n r : ℕ} (rp : 1≤r) (H : ℚ) (i : Dir r) (c : ℤ) :
    (∑a∈(pairs n (point (direction r i)) c).toFinset, PaperPattern.kernels n H [a.1] [a.2])=
    sumF (pairs n (point (direction r i)) c) (SecondAxisClipping.own n H (point (direction r i))) := by
  let d:=point (direction r i)
  let A:=(pairs n d c).toFinset
  let f:=SecondAxisClipping.own n H d
  have perm : A.image Prod.swap=A := by
    ext a;constructor
    · intro h
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (swap_pair i c (List.mem_toFinset.mp hb))
    · intro h
      exact Finset.mem_image.mpr ⟨a.swap,List.mem_toFinset.mpr (swap_pair i c (List.mem_toFinset.mp h)),Prod.swap_swap _⟩
  calc
    _ = ∑a∈A,f a.swap := Finset.sum_congr rfl (fun a ha=>singleton_kernel rp i c H (List.mem_toFinset.mp ha))
    _ = ∑a∈A.image Prod.swap,f a := (Finset.sum_image (fun _ _ _ _ h=>Prod.swap_injective h)).symm
    _ = _ := by rw [perm];exact List.sum_toFinset _ (ReflectionCount.nodup n d c)

/-- Section 5's axis indicator estimate, with exactly the size-two
normalized pattern error. No division by a possibly small vacancy
probability is used. The same identity serves a pair of distinct roots. -/
theorem axis_indicator {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n)
    (support : ∀o∈L.outcomes,gridOK n (dirs (R n)) o=true)
    (α β δ : ℝ) (dp : 0≤δ) (i : Dir (R n)) (c : ℤ)
    (pattern : ∀a∈pairs n (point (direction (R n) i)) c,
      |(n:ℝ)^2*((joint w hn L H σ hp lo hi).average (fun o=>present o a):ℝ)-
       α*β*(PaperPattern.kernels n H [a.1] [a.2]:ℝ)|≤δ) :
    let d:=point (direction (R n) i)
    |((joint w hn L H σ hp lo hi).average (vacancy (R n) d c):ℝ)-(1-α*β*(density n H d c:ℝ))|≤δ := by
  classical
  let d:=point (direction (R n) i)
  let A:=(pairs n d c).toFinset
  let P:=joint w hn L H σ hp lo hi
  let f:=fun a : RootPair=>(P.average (fun o=>present o a):ℝ)
  let g:=fun a : RootPair=>(PaperPattern.kernels n H [a.1] [a.2]:ℝ)
  have np : 0<(n:ℝ)^2:=pow_pos (by exact_mod_cast Nat.zero_lt_of_lt hn) _
  have each (a) (ha : a∈A) : |f a-α*β*g a/(n:ℝ)^2|≤δ/(n:ℝ)^2 := by
    have h:=pattern a (List.mem_toFinset.mp ha)
    have eq : f a-α*β*g a/(n:ℝ)^2=((n:ℝ)^2*f a-α*β*g a)/(n:ℝ)^2 := by field_simp
    rw [eq,abs_div,abs_of_pos np]
    exact div_le_div_of_nonneg_right h np.le
  have card := ReflectionCount.board_cap n d c (dirs_nonzero d (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩ : d∈dirs (R n)))
  have size : (A.card:ℝ)≤(n:ℝ)^2 := by
    dsimp [A];rw [List.toFinset_card_of_nodup (ReflectionCount.nodup n d c)]
    exact_mod_cast (by simpa only [pow_two] using card : (pairs n d c).length≤n^2)
  have cmp:=(Finset.abs_sum_le_sum_abs (fun a=>f a-α*β*g a/(n:ℝ)^2) A).trans (Finset.sum_le_sum each)
  have bound : |∑a∈A,(f a-α*β*g a/(n:ℝ)^2)|≤δ := by
    apply cmp.trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right size (div_nonneg dp np.le)).trans_eq (by field_simp)
  have vac:=congrArg (fun z : ℚ=>(z:ℝ)) (joint_vacancy w hn L H σ hp lo hi support i c)
  push_cast at vac
  have gsum :=congrArg (fun z : ℚ=>(z:ℝ)) (total_singletons (n:=n) w.positiveR H i c)
  push_cast at gsum
  change (∑a∈A,g a)=_ at gsum
  change |(P.average (vacancy (R n) d c):ℝ) - (1-α*β*(density n H d c:ℝ))|≤δ
  change (P.average (vacancy (R n) d c):ℝ) = 1-∑a∈A,f a at vac
  rw [vac]
  unfold density
  push_cast
  rw [←gsum,show (1-∑a∈A,f a)-(1-α*β*((∑a∈A,g a)/(n:ℝ)^2)) = -(∑a∈A,(f a-α*β*g a/(n:ℝ)^2)) by
    simp_rw [div_eq_mul_inv];rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum];ring,abs_neg]
  exact bound

end
end NoFourCircle.MomentVacancy
