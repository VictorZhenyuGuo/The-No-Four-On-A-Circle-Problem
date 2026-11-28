import NoFourOnACircleV3_2_ConcreteRecords
/-! # Transferring every polynomial identity on the legal support to the signed leading law -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open FixedOrder
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev TagPair := Finset ThirdLayer.Site × Finset ThirdLayer.Site
def signature (t : Monomial) : TagPair := (t.first,t.second)
def coefficient (P : Poly) (s : TagPair) : ℚ := (P.map (fun t=>if signature t=s then t.coeff else 0)).sum

private theorem coefficient_cons (u : Monomial) (P : Poly) (s : TagPair) :
    coefficient (u::P) s=(if signature u=s then u.coeff else 0)+coefficient P s := by simp [coefficient]

def subqueries (s : TagPair) := s.1.powerset ×ˢ s.2.powerset

private theorem low (s t : TagPair) : s∈subqueries t ↔ s.1⊆t.1 ∧ s.2⊆t.2 := by simp [subqueries]

private theorem shift (u : Monomial) (D : Finset TagPair) :
    ∑s∈D,(if signature u=s then u.coeff else 0)=if signature u∈D then u.coeff else 0 := by simp

/-- Evaluating on a history is the sum of coefficients of all subqueries. -/
theorem cumulative (P : Poly) (s : TagPair) :
    eval s.1.toList s.2.toList P=∑q∈subqueries s,coefficient P q := by
  induction P with
  | nil => simp [eval,coefficient]
  | cons t P ih =>
    simp only [coefficient_cons,Finset.sum_add_distrib,shift,←ih]
    change score s.1.toList s.2.toList t+_=_
    congr 1
    by_cases good : signature t∈subqueries s
    · have incl:=(low _ _).mp good
      rw [if_pos good]
      apply if_pos
      exact ⟨fun x hx=>Finset.mem_toList.mpr (incl.1 hx),fun x hx=>Finset.mem_toList.mpr (incl.2 hx)⟩
    · rw [if_neg good]
      apply if_neg
      rintro ⟨one,two⟩
      exact good ((low _ _).mpr ⟨fun x hx=>Finset.mem_toList.mp (one x hx),fun x hx=>Finset.mem_toList.mp (two x hx)⟩)

private theorem smaller {s t : TagPair} (below : s∈subqueries t) (ne : s≠t) :
    s.1.card+s.2.card<t.1.card+t.2.card := by
  obtain ⟨a,b⟩:=(low _ _).mp below
  have aa:=Finset.card_le_card a
  have bb:=Finset.card_le_card b
  by_contra! bad
  exact ne (Prod.ext (Finset.eq_of_subset_of_card_le a (by omega)) (Finset.eq_of_subset_of_card_le b (by omega)))

/-- Equality of all legal pointwise evaluations is equality of coefficients
on every legal query, even if the ambient set is infinite. -/
theorem legal_coefficient (ok : TagPair→Prop) (down : ∀s t,t∈subqueries s → ok s → ok t) (P Q : Poly)
    (h : ∀s,ok s→eval s.1.toList s.2.toList P=eval s.1.toList s.2.toList Q) (s : TagPair) (legal : ok s) :
    coefficient P s=coefficient Q s := by
  generalize eq:s.1.card+s.2.card=k
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have cum:=h s legal
    have mem : s∈subqueries s := (low _ _).mpr ⟨fun _ a=>a,fun _ a=>a⟩
    rw [cumulative,cumulative,←Finset.sum_erase_add _ _ mem,←Finset.sum_erase_add _ _ mem] at cum
    have eqs : ∑t∈(subqueries s).erase s,coefficient P t=∑t∈(subqueries s).erase s,coefficient Q t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ne,inside⟩:=Finset.mem_erase.mp ht
      exact ih _ (eq ▸ smaller inside ne) t (down s t inside legal) rfl
    linarith only [cum,eqs]

private theorem regroup (P : Poly) (L : TagPair→ℚ) (D : Finset TagPair) (cover : ∀t∈P,signature t∈D) :
    predicted P (fun I Q=>L (I,Q))=∑s∈D,coefficient P s*L s := by
  induction P with
  | nil => simp [predicted,coefficient]
  | cons t P ih =>
    simp only [coefficient_cons,add_mul,Finset.sum_add_distrib]
    have onlyHit : ∑s∈D,(if signature t=s then t.coeff else 0)*L s=t.coeff*L (signature t) := by
      simp_rw [ite_mul,zero_mul]
      simp [cover t List.mem_cons_self]
    rw [onlyHit,←ih (fun z hz=>cover z (List.mem_cons_of_mem t hz))]
    rfl

/-- Any signed functional supported on a downward closed compatibility
family respects all true polynomial identities on that family. -/
theorem transfer_legal_identity (ok : TagPair→Prop) (down : ∀s t,t∈subqueries s → ok s → ok t) (P Q : Poly)
    (h : ∀s,ok s→eval s.1.toList s.2.toList P=eval s.1.toList s.2.toList Q)
    (L : TagPair→ℚ) (zero : ∀s,¬ok s→L s=0) :
    predicted P (fun I J=>L (I,J))=predicted Q (fun I J=>L (I,J)) := by
  let D:=(P++Q).toFinset.image signature
  have mem (t : Monomial) (ht : t∈P++Q) : signature t∈D :=Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ht)
  rw [regroup P L D (fun t ht=>mem t (List.mem_append_left Q ht)),regroup Q L D (fun t ht=>mem t (List.mem_append_right P ht))]
  apply Finset.sum_congr rfl
  intro s _
  by_cases yes : ok s
  · rw [legal_coefficient ok down P Q h s yes]
  · rw [zero s yes,mul_zero,mul_zero]

/-- In particular the true leading expressions of Section 3 identify
polynomials exactly on the legal grid histories, without any positivity
or normalization requirement. -/
theorem leading_identity (n : ℕ) (α β H : ℚ) (P Q : Poly)
    (h : ∀s : TagPair,QueryCompatible n s.1 s.2→eval s.1.toList s.2.toList P=eval s.1.toList s.2.toList Q) :
    predicted P (leading n α β H)=predicted Q (leading n α β H) := by
  refine transfer_legal_identity (fun s=>QueryCompatible n s.1 s.2) ?_ P Q h (fun s=>leading n α β H s.1 s.2) ?_
  · intro s t hs legal
    obtain ⟨left,right⟩:=(low _ _).mp hs
    exact legal.mono (Finset.image_mono _ left) (Finset.image_mono _ right)
  · intro s ne;simp [leading,ne]

end
end NoFourCircle.ThirdLayer.PopulationTransfer
