import NoFourOnACircleV3_2_PopulationAlteration

/-! # Finite alteration preserves the actual host, including its given list order -/
namespace NoFourCircle.HostDeletion
open JointPattern ThirdLayer.TwoAxisRoots SquareDeletion FirstSource ThirdLayer ThirdLayer.PopulationTransfer TwoColourPopulation Alteration
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem filter_sublist_host {α : Type*} {B L : List α} (sub : B.Sublist L) (nd : L.Nodup)
    (p : α→Bool) (support : ∀x∈L,p x=true→x∈B) : (L.filter p).Sublist B := by
  induction sub with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    have hp : p a=false := by
      cases e:p a with
      | false=>rfl
      | true=>exact False.elim ((List.nodup_cons.mp nd).1 (h.subset (support a (by simp) e)))
    rw [List.filter_cons,hp]
    exact ih (List.nodup_cons.mp nd).2 (fun x hx px=>support x (List.mem_cons_of_mem _ hx) px)
  | @cons₂ l₁ l₂ a h ih =>
    have rest : ∀x∈l₂,p x=true→x∈l₁ := by
      intro x hx px
      rcases List.mem_cons.mp (support x (List.mem_cons_of_mem _ hx) px) with eq|inside
      · exact False.elim ((List.nodup_cons.mp nd).1 (eq ▸hx))
      · exact inside
    have step:=ih (List.nodup_cons.mp nd).2 rest
    rw [List.filter_cons]
    split
    · exact List.Sublist.cons₂ _ step
    · exact List.Sublist.cons _ step

def hostExperiment {n : ℕ} (B : List GridPoint) (sub : B.Sublist (squarePoints n))
    (P : Population (Finset ThirdLayer.Site)) (A : Finset (Finset ThirdLayer.Site))
    (ok : cover P A) (hosted : ∀o,∀p∈P.outcome o,point p∈B) : FiniteExperiment B :=
  { experiment (n:=n) P A ok with
    inHost:=by
      intro a ha
      obtain ⟨o,_,rfl⟩:=List.mem_map.mp ha
      exact filter_sublist_host sub (gridRows_nodup n 0 n) _ (fun p _ hp=>
        hosted o (loc p) (of_decide_eq_true hp)) }

@[simp] theorem hostExperiment_trials {n : ℕ} (B : List GridPoint) (sub : B.Sublist (squarePoints n))
    (P : Population (Finset ThirdLayer.Site)) (A) (ok : cover P A)
    (hosted : ∀o,∀p∈P.outcome o,point p∈B) :
    (hostExperiment B sub P A ok hosted).trials=(experiment (n:=n) P A ok).trials := rfl

theorem host_score {n : ℕ} (B : List GridPoint) (sub : B.Sublist (squarePoints n))
    (P : Population (Finset ThirdLayer.Site)) (A) (ok : cover P A)
    (hosted : ∀o,∀p∈P.outcome o,point p∈B) (board : ∀o,P.outcome o⊆grid n) :
    P.average (fun S=>(S.card:ℚ))-(∑z∈A,P.average (fun S=>event S z))≤(hostMaximum B:ℚ) := by
  have bound:=finite_experiment_bound (hostExperiment B sub P A ok hosted)
  rw [hostExperiment_trials,size_mean P A ok board,obstruction_mean P A ok] at bound
  exact bound

end
end NoFourCircle.HostDeletion
