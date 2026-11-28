import NoFourOnACircleV3_3_DeletionGeometry
import NoFourOnACircleV3_2_ActualObstructions

/-! The deterministic upper bound for every raw three-layer outcome, before
any forbidden configurations are removed. -/
namespace NoFourCircle.ActualDeletion
open ThirdGraph ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open ThirdLayer.ThirdSpread ThirdLayer.TwoAxisRoots SquareDeletion TwoColourPopulation PaperScale FirstDirections
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem horizontal_axis {a b c d y z : ℤ} (ab : a≠b) (cd : c≠d) (sums : a+b=c+d) :
    ProbeGraph.axisOf (a,y) (b,y) = ProbeGraph.axisOf (c,z) (d,z) := by
  funext v
  apply propext
  simp only [ProbeGraph.axisOf, sub_self, zero_mul, add_zero, mul_eq_zero,
    sub_ne_zero.mpr ab.symm, sub_ne_zero.mpr cd.symm, false_or]
  omega

private theorem horizontal_heavy {r : ℕ} (hr : 1≤r) : ((1:ℤ),0)∈FirstDirections.heavy r := by
  apply Finset.mem_filter.mpr
  refine ⟨(mem_box ..).mpr ?_, by decide⟩
  simpa [FirstLineGraph.height] using hr

/-- The row and chord-axis restrictions imply the paper's finite cap even
when the candidate set still contains light collinear or cyclic quadruples. -/
theorem finite_raw_cap {n : ℕ} (Y : Finset ThirdLayer.Site) (box : Y⊆grid n)
    (rows : ∀ y : ℤ, (Y.filter (fun p => p.2=y)).card≤3)
    (axes : ∀x∈Y,∀y∈Y,∀z∈Y,∀t∈Y,x≠y → z≠t → x.2=y.2 → z.2=t.2 →
      ProbeGraph.axisOf x y=ProbeGraph.axisOf z t → (x=z ∧ y=t) ∨ (x=t ∧ y=z)) :
    Y.card ≤ (5*n-3)/2 := by
  rw [←ordered_card Y box]
  apply raw_union_bound List.filter_sublist
  · intro y a b c d ab bc cd ha hb hc hd
    have mem {x : ℕ} (hx : (⟨(x:ℤ),(y:ℤ)⟩ : GridPoint)∈orderedSites n Y) :
        ((x:ℤ),(y:ℤ))∈Y.filter (fun p => p.2=(y:ℤ)) :=
      Finset.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hx).2, rfl⟩
    let Z : Finset ThirdLayer.Site := {((a:ℤ),(y:ℤ)),((b:ℤ),(y:ℤ)),((c:ℤ),(y:ℤ)),((d:ℤ),(y:ℤ))}
    have sub : Z⊆Y.filter (fun p=>p.2=(y:ℤ)) := by
      intro p hp
      simp only [Z,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact mem ha
      · exact mem hb
      · exact mem hc
      · exact mem hd
    have size : Z.card=4 := by
      have h1 : a≠b := by omega
      have h2 : a≠c := by omega
      have h3 : a≠d := by omega
      have h4 : b≠c := by omega
      have h5 : b≠d := by omega
      have h6 : c≠d := by omega
      simp [Z, Prod.mk.injEq, h1,h2,h3,h4,h5,h6]
    have cap := (Finset.card_le_card sub).trans (rows y)
    omega
  · intro y z a b c d yz ab cd ha hb hc hd eq
    have mem {x y : ℕ} (hx : (⟨(x:ℤ),(y:ℤ)⟩ : GridPoint)∈orderedSites n Y) :
        ((x:ℤ),(y:ℤ))∈Y := of_decide_eq_true (List.mem_filter.mp hx).2
    have ne1 : ((a:ℤ),(y:ℤ))≠((b:ℤ),(y:ℤ)) := by intro h;have := congrArg Prod.fst h;omega
    have ne2 : ((c:ℤ),(z:ℤ))≠((d:ℤ),(z:ℤ)) := by intro h;have := congrArg Prod.fst h;omega
    have axis := horizontal_axis (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ)) (d:=(d:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ)) (by exact_mod_cast (show a≠b by omega))
      (by exact_mod_cast (show c≠d by omega)) (by exact_mod_cast eq)
    have out := axes _ (mem ha) _ (mem hb) _ (mem hc) _ (mem hd) ne1 ne2 rfl rfl axis
    rcases out with ⟨h,_⟩ | ⟨h,_⟩ <;> have he := congrArg Prod.snd h <;> omega

variable {c : ℝ} {n : ℕ} (E : Construction c n) (w : MomentPaperWindow E)
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)

/-- Unconditional per-atom cap for the actual third sampler supplied by the
construction. The rate and moment window are the already-proved construction
parameters, not a union-size premise. -/
theorem actual_union_cap (o : (actualUnion E w degrees).Ω) :
    ((actualUnion E w degrees).outcome o).card ≤ (5*n-3)/2 := by
  let Y := (actualUnion E w degrees).outcome o
  have horiz := horizontal_heavy E.window.positiveR
  apply finite_raw_cap Y (union_board E w degrees o)
  · intro y
    simpa only [ThirdLayer.aligned, one_mul, zero_mul, sub_zero, sub_eq_zero,
      decide_eq_true_eq] using union_heavy_line E w degrees o (1,0) (0,y) horiz
  · intro x hx y hy z hz t ht nx nz xy zt eq
    have heavy {a b : ThirdLayer.Site} (ab : a.2=b.2) : (model E).heavy a b=true := by
      apply List.any_eq_true.mpr
      refine ⟨(1,0), Finset.mem_toList.mpr horiz, ?_⟩
      simp [ThirdLayer.aligned, ab]
    exact union_heavy_axis E w degrees o x y z t hx hy hz ht nx nz (heavy xy) (heavy zt) eq

end
end NoFourCircle.ActualDeletion
