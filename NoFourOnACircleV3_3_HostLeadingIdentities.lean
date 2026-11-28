import NoFourOnACircleV3_3_HostTransfer
import NoFourOnACircleV3_2_LegalHistory

/-! # Exact polynomial identities on legal host histories -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open RootTestGeometry FirstDirections PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

theorem query_mono {n host} {I Q S T : Finset ThirdLayer.Site}
    (h : QueryCompatible n host S T) (old : I ⊆ S) (new : Q ⊆ T) : QueryCompatible n host I Q :=
  ⟨h.1.mono (Finset.image_mono _ old) (Finset.image_mono _ new),
    (Finset.image_mono _ old).trans h.2.1, (Finset.image_mono _ new).trans h.2.2⟩

/-- Exact support identities pass to the signed host leading functional;
no positivity or independence of that functional is assumed. -/
theorem leading_identity (n : ℕ) (host : Finset GridPoint) (α β H : ℚ) (P Q : Poly)
    (h : ∀ s : TagPair, QueryCompatible n host s.1 s.2 →
      eval s.1.toList s.2.toList P = eval s.1.toList s.2.toList Q) :
    predicted P (leading n host α β H) = predicted Q (leading n host α β H) := by
  refine transfer_legal_identity (fun s => QueryCompatible n host s.1 s.2) ?_ P Q h
    (fun s => leading n host α β H s.1 s.2) ?_
  · intro s t inside legal
    have sub : t.1 ⊆ s.1 ∧ t.2 ⊆ s.2 := by simpa only [subqueries,Finset.mem_product,Finset.mem_powerset] using inside
    exact query_mono legal sub.1 sub.2
  · intro s no
    exact if_neg no

/-- Every universal identity using line uniqueness and axis uniqueness is
valid for the host leading law as well as for its actual population. -/
theorem leading_history_identity {n : ℕ} (host : Finset GridPoint) (m : Model)
    (dm : m.dirs = inventory (R n)) (α β H : ℚ) (P Q : Poly)
    (eq : ∀ S T, History n m S T → eval S T P = eval S T Q) :
    predicted P (leading n host α β H) = predicted Q (leading n host α β H) := by
  apply leading_identity n host α β H P Q
  intro s legal
  exact eq _ _ (legal_history m dm s legal.1)

end
end NoFourCircle.HostTransfer
