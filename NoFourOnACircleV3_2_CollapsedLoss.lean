import NoFourOnACircleV3_2_Identification

/-! # The total cost of arbitrary repeated free-line marks -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open FirstSource RootTestGeometry TwoAxisRoots JointPattern PopulationTransfer RowConditional PaperScale FirstDirections SecondGraph RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

def crossCodes {m : ℕ} (lines : Fin m→Carrier) := (Finset.univ : Finset (Fin m→Fin m)).filter (fun ρ=>
  ∃i j,ρ i=ρ j ∧ properPin (lines i) (lines j).p (lines j).d)

def repeated {m : ℕ} (n : ℕ) (lines : Fin m→Carrier) := (box n lines).filter (fun x=>code x∈crossCodes lines)

/-- The physical exceptional sum is partitioned exactly, with no multiplier
for a class shared by three or more original occurrences. -/
theorem partition {m : ℕ} (n : ℕ) (lines : Fin m→Carrier) (f : (Fin m→Site)→ℚ) :
    (∑x∈repeated n lines,f x)=∑ρ∈crossCodes lines,∑x∈stratum n lines ρ,f x := by
  have split:=Finset.sum_fiberwise_of_maps_to (s:=repeated n lines) (t:=crossCodes lines) (g:=code)
    (fun x hx=>(Finset.mem_filter.mp hx).2) f
  rw [←split];apply Finset.sum_congr rfl;intro ρ hρ
  congr 1;ext x
  simp only [repeated,stratum,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,_⟩,b⟩;exact ⟨a,b⟩
  · rintro ⟨a,b⟩;exact ⟨⟨a,b ▸ hρ⟩,b⟩

theorem collapsed_loss {n m : ℕ} (E : Experiment n) (α ε : ℚ) (cap : ℕ)
    (ap : 0≤α) (a1 : α≤1) (ep : ε≤1) (hs : 0≤E.threshold)
    (law : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) ε cap)
    (T : Finset Site) (lines : Fin m→Carrier) (coeff : (Fin m→Site)→E.law.Ω→ℚ)
    (K : ℚ) (kp : 0≤K) (bounded : ∀x∈repeated n lines,∀o∈E.atoms,|coeff x o|≤K)
    (small : T.card+m≤cap) (rank : T.card+m≤(B n)^10001) :
    |signedChoices E.atoms E.law.mass (oldUnion E) T (repeated n lines) (fun x=>Finset.univ.image x) coeff| ≤
      (m^m:ℕ)*(4*((2*W E.height)/n)^T.card*K*(2*W E.height)^m/n) := by
  let A:=2*W E.height
  let fixed:=4*(A/n)^T.card*K
  have aa : (1:ℚ)≤A := by
    have z:=E.height_pos
    have z1 : (1:ℚ)≤1+E.height:=by linarith
    have w : (1:ℚ)≤W E.height:=one_le_pow₀ z1
    dsimp [A];linarith only [w]
  have a0 : 0≤A:=zero_le_one.trans aa
  have nn : 0≤(n:ℚ):=by positivity
  have ell : 0≤fixed := by dsimp [fixed];positivity
  let active:=fun (x : Fin m→Site)=>if Disjoint T (Finset.univ.image x) then
    ∑o∈E.atoms,E.law.mass o*event (oldUnion E o) (T∪Finset.univ.image x)*coeff x o else 0
  change |∑x∈repeated n lines,active x|≤(m^m:ℕ)*(fixed*A^m/n)
  rw [partition]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have localBound (ρ) (hρ : ρ∈crossCodes lines) : |∑x∈stratum n lines ρ,active x|≤fixed*A^m/n := by
    obtain ⟨i,j,e,inj⟩:=(Finset.mem_filter.mp hρ).2
    have pos : 0<(classes ρ).card:=Finset.card_pos.mpr ⟨ρ i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have b : (classes ρ).card-1+1=(classes ρ).card:=by omega
    have lim : (classes ρ).card≤m :=by simpa [classes] using (Finset.card_image_le (f:=ρ) (s:=Finset.univ))
    have cover : stratum n lines ρ⊆repeated n lines :=by
      intro x hx;obtain ⟨u,v⟩:=Finset.mem_filter.mp hx;exact Finset.mem_filter.mpr ⟨u,v ▸hρ⟩
    have val:=actual_signed_choices E α ε cap ap a1 ep hs law T (stratum n lines ρ) (fun x=>Finset.univ.image x) coeff K kp
      (fun x hx=>bounded x (cover hx)) ((classes ρ).card-1) (fun x hx=>b ▸actual_arity x hx)
      (collapsed_count n lines ρ i j e inj) (by omega) (by omega)
    change |∑x∈stratum n lines ρ,active x|≤fixed*A^((classes ρ).card-1+1)/n at val
    rw [b] at val
    exact val.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aa lim) ell) nn)
  apply (Finset.sum_le_sum localBound).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have num : (crossCodes lines).card≤m^m := (Finset.card_le_univ _).trans_eq (number_of_codes m)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)

end
end NoFourCircle.ThirdLayer.LineExceptions
