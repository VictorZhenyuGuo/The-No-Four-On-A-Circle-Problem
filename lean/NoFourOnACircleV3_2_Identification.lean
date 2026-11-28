import NoFourOnACircleV3_2_FreeLineLoss

/-! # Identification patterns for arbitrary repeated line-site occurrences

Every scalar tuple is assigned a canonical representative of each distinct
site. The exceptional count uses the number of distinct sites even when
three or more occurrences coincide. -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open RootTestGeometry TwoAxisRoots JointPattern PopulationTransfer RowConditional PaperScale FirstDirections SecondGraph RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

def code {m : ℕ} (x : Fin m→Site) (i : Fin m) : Fin m :=
  let pick : Set.range x → Fin m := fun v=>v.property.choose
  pick ⟨x i,i,rfl⟩

theorem code_value {m : ℕ} (x : Fin m→Site) (i : Fin m) : x (code x i)=x i :=
  (show ∃j,x j=x i from ⟨i,rfl⟩).choose_spec

theorem code_iff {m : ℕ} (x : Fin m→Site) (i j : Fin m) : code x i=code x j ↔ x i=x j := by
  refine ⟨fun h=>(code_value x i).symm.trans ((congrArg x h).trans (code_value x j)),?_⟩
  intro h;unfold code
  exact congrArg (fun v : Set.range x=>v.property.choose) (Subtype.ext h)

def classes {m : ℕ} (ρ : Fin m→Fin m) := Finset.univ.image ρ

def stratum {m : ℕ} (n : ℕ) (lines : Fin m→Carrier) (ρ : Fin m→Fin m) :=
  (box n lines).filter (fun x=>code x=ρ)

theorem number_of_codes (m : ℕ) : Fintype.card (Fin m → Fin m)=m^m := by simp

theorem sum_over_strata {m : ℕ} (n : ℕ) (lines : Fin m→Carrier) (f : (Fin m→Site)→ℚ) :
    (∑x∈box n lines,f x)=∑ρ : Fin m→Fin m,∑x∈stratum n lines ρ,f x := by
  exact (Finset.sum_fiberwise_of_maps_to (s:=box n lines) (t:=Finset.univ) (g:=code) (fun _ _=>Finset.mem_univ _) f)
    |>.symm

theorem actual_arity {m n} {lines : Fin m→Carrier} {ρ : Fin m→Fin m} (x) (hx : x∈stratum n lines ρ) :
    (Finset.univ.image x).card=(classes ρ).card := by
  have codeEq:= (Finset.mem_filter.mp hx).2
  have equal : (classes ρ).image x=Finset.univ.image x := by
    rw [classes,Finset.image_image]
    have eq : x∘ρ=x := funext (fun i=>codeEq ▸code_value x i)
    rw [eq]
  rw [←equal]
  apply Finset.card_image_iff.mpr
  rintro a ha b hb eq
  change a∈Finset.univ.image ρ at ha
  change b∈Finset.univ.image ρ at hb
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
  rw [←codeEq] at eq ⊢
  rw [code_value x i,code_value x j] at eq
  exact (code_iff x i j).mpr eq

/-- Two different support lines within any one class save a choice. The
remaining classes are unrestricted, including classes with further repeated
occurrences. -/
theorem collapsed_count {m : ℕ} (n : ℕ) (lines : Fin m→Carrier) (ρ : Fin m→Fin m)
    (i j : Fin m) (same : ρ i=ρ j)
    (proper : properPin (lines i) (lines j).p (lines j).d) :
    (stratum n lines ρ).card≤n^((classes ρ).card-1) := by
  let B:=classes ρ
  let b : B:=⟨ρ i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let fiber (t : B) := if t=b then pins n (lines i) (lines j).p (lines j).d else sites n (lines t.val)
  let project (x : Fin m→Site) (t : B) := x t.val
  have yes (x) (hx : x∈stratum n lines ρ) (t) : x (ρ t)=x t := (Finset.mem_filter.mp hx).2 ▸code_value x t
  have where_is (x) (hx : x∈stratum n lines ρ) (t) : x t∈sites n (lines t) :=
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 t
  have mono : (stratum n lines ρ).card≤(Fintype.piFinset fiber).card := by
    apply Finset.card_le_card_of_injOn project
    · intro x hx;apply Fintype.mem_piFinset.mpr;intro t
      by_cases eq : t=b
      · subst t;simp only [fiber,if_pos rfl];change x (ρ i)∈_
        apply Finset.mem_filter.mpr
        refine ⟨yes x hx i ▸where_is x hx i,?_⟩
        rw [same,yes x hx j];exact (Finset.mem_filter.mp (where_is x hx j)).2
      · simpa only [fiber,if_neg eq] using where_is x hx t.val
    · intro x hx y hy eq;funext t
      let v : B:=⟨ρ t,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact (yes x hx t).symm.trans ((congrFun eq v).trans (yes y hy t))
  apply mono.trans
  rw [Fintype.card_piFinset,←Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have bound : (fiber b).card≤1:=by simpa [fiber] using pin_count n (lines i) (lines j).p (lines j).d proper
  have rest : (∏t∈Finset.univ.erase b,(fiber t).card)≤n^((classes ρ).card-1) := by
    calc
      _ ≤ ∏_t∈(Finset.univ.erase b),n := by
        apply Finset.prod_le_prod';intro t ht
        simpa [fiber,(Finset.mem_erase.mp ht).1] using line_card n (lines t.val).d (lines t.val).nz (lines t.val).p
      _ = _ := by simp [B]
  exact (Nat.mul_le_mul rest bound).trans_eq (Nat.mul_one _)

end
end NoFourCircle.ThirdLayer.LineExceptions
