import NoFourOnACircleV3_3_GeometricChordStatistics

/-! # The literal finite-set chord-length proposition -/
namespace NoFourCircle.GeometricChords
open ChordEnergy Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Proposition 8.5 on the actual point set, actual chords, and actual endpoint counts. -/
theorem length_deficit {n : ℕ} (hn : 3≤n) (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : IsAdmissible X.toList)
    (cap : ∀j : ℕ,j<n → endpointWeight X j≤4) :
    max 0 (Q X-((n:ℝ)-1)*(3*(n:ℝ)-2))/((n:ℝ)-2)^2≤5*(n:ℝ)-3-2*(X.card:ℝ) := by
  obtain ⟨rs,len,inside,eq,count⟩:=representation X box legal
  have law : ∀ (p q r s : GridPoint), p∈X → q∈X → r∈X → s∈X → ¬Forbidden p q r s := by
    intro p q r s hp hq hr hs
    exact legal.2 p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)
      r (Finset.mem_toList.mpr hr) s (Finset.mem_toList.mpr hs)
  have rowcap (j : ℕ) (hj : j<n) : columnWeight rs j≤4 := by
    rw [←endpointWeight_points 0 j rs,eq]
    exact cap j hj
  have bound:=PaperChordLengths.length_deficit hn (fun p=>p∈X) law rs inside len rowcap
  rw [count,←Q_points 0 rs,eq] at bound
  exact bound

/-- The squared threshold defining longChords is exactly the manuscript's
ordinary Euclidean length threshold n/sqrt(log n). -/
theorem mem_longChords_iff {n : ℕ} (hn : 3≤n) (X : Finset GridPoint) (p q : GridPoint) :
    (p,q)∈longChords n X ↔ (p,q)∈chords X ∧
      (n:ℝ)/Real.sqrt (Real.log n)≤(q.x:ℝ)-p.x := by
  have lp : 0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have root : 0<Real.sqrt (Real.log (n:ℝ)):=Real.sqrt_pos.2 lp
  have sqroot:=Real.sq_sqrt lp.le
  simp only [longChords,Finset.mem_filter]
  constructor
  · rintro ⟨hc,hh⟩
    have order : (p.x:ℝ)<q.x:=by exact_mod_cast (mem_chords.mp hc).2.2.2
    have non : 0≤((q.x:ℝ)-p.x)*Real.sqrt (Real.log n):=mul_nonneg (sub_nonneg.mpr order.le) root.le
    have identity : (((q.x:ℝ)-p.x)*Real.sqrt (Real.log n))^2=Real.log n*((p.x:ℝ)-q.x)^2 := by
      rw [mul_pow,sqroot]
      ring
    have square : (n:ℝ)^2≤(((q.x:ℝ)-p.x)*Real.sqrt (Real.log n))^2:=hh.trans_eq identity.symm
    exact ⟨hc,(div_le_iff₀ root).mpr ((sq_le_sq₀ (Nat.cast_nonneg n) non).mp square)⟩
  · rintro ⟨hc,hh⟩
    have order : (p.x:ℝ)<q.x:=by exact_mod_cast (mem_chords.mp hc).2.2.2
    have non : 0≤((q.x:ℝ)-p.x)*Real.sqrt (Real.log n):=mul_nonneg (sub_nonneg.mpr order.le) root.le
    have square := (sq_le_sq₀ (Nat.cast_nonneg n) non).mpr ((div_le_iff₀ root).mp hh)
    refine ⟨hc,square.trans_eq ?_⟩
    rw [mul_pow,sqroot]
    ring

/-- A bounded remainder in the long-chord conclusion on actual finite sets. -/
theorem long_chord_size {n : ℕ} (hn : 3≤n) (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : IsAdmissible X.toList)
    (cap : ∀j : ℕ,j<n → endpointWeight X j≤4)
    (θ : ℝ) (many : θ*(n:ℝ)≤((longChords n X).card:ℝ)) :
    (X.card:ℝ)≤(5*(n:ℝ)-3)/2-θ*(n:ℝ)/(2*Real.log n)+3/2 := by
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have n3 : (3:ℝ)≤n:=by exact_mod_cast hn
  have lp : 0<Real.log (n:ℝ):=Real.log_pos (by linarith)
  have deficit:=length_deficit hn X box legal cap
  have denom : 0<((n:ℝ)-2)^2:=sq_pos_of_pos (by linarith)
  have bound:=(div_le_iff₀ denom).mp deficit
  let d : ℝ:=5*(n:ℝ)-3-2*(X.card:ℝ)
  have dz : 0≤d:=le_trans (div_nonneg (le_max_left ..) denom.le) deficit
  have ene : Q X≤((n:ℝ)-1)*(3*(n:ℝ)-2)+d*((n:ℝ)-2)^2 := by
    have h:=le_max_right (0:ℝ) (Q X-((n:ℝ)-1)*(3*(n:ℝ)-2))
    dsimp [d]
    linarith
  have sqle : ((n:ℝ)-2)^2≤(n:ℝ)^2:=by nlinarith only [n3]
  have dene:=mul_le_mul_of_nonneg_left sqle dz
  have ene' : Q X≤(d+3)*(n:ℝ)^2:=by nlinarith only [ene,dene,n3]
  have lo:=long_energy hn X
  have hi:=mul_le_mul_of_nonneg_left ene' lp.le
  have ml:=mul_le_mul_of_nonneg_left many (sq_nonneg (n:ℝ))
  have total : (n:ℝ)^2*(θ*(n:ℝ))≤(n:ℝ)^2*(Real.log n*(d+3)) := by
    calc _≤(n:ℝ)^2*((longChords n X).card:ℝ):=ml
         _≤Real.log n*Q X:=lo
         _≤Real.log n*((d+3)*(n:ℝ)^2):=hi
         _=_:=by ring
  have cancel:=(mul_le_mul_iff_right₀ (sq_pos_of_pos np)).mp total
  have dvd : θ*(n:ℝ)/Real.log n≤d+3:=(div_le_iff₀ lp).mpr (cancel.trans_eq (mul_comm ..))
  dsimp [d] at dvd
  have eq : θ*(n:ℝ)/(2*Real.log n)=(θ*(n:ℝ)/Real.log n)/2:=by ring
  rw [eq]
  linarith only [dvd]

/-- The asymptotic consequence is uniform over all actual admissible finite sets. -/
theorem long_chord_asymptotic (θ ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀X : Finset GridPoint,X⊆(squarePoints n).toFinset → IsAdmissible X.toList →
      (∀j : ℕ,j<n → endpointWeight X j≤4) → θ*(n:ℝ)≤((longChords n X).card:ℝ) →
      (X.card:ℝ)≤(5*(n:ℝ)-3)/2-(θ/2-ε)*(n:ℝ)/Real.log n := by
  filter_upwards [(tendsto_order.mp PaperChordLengths.coefficient_error_tendsto).2 ε ep,
    eventually_ge_atTop (3:ℕ)] with n he hn
  intro X box legal cap many
  have bound:=long_chord_size hn X box legal cap θ many
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have lp : 0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have error:=(div_lt_iff₀ (show 0<2*(n:ℝ) by positivity)).mp he
  have small : (3/2:ℝ)≤ε*(n:ℝ)/Real.log n := by
    apply (le_div_iff₀ lp).mpr
    linarith only [error]
  calc _≤(5*(n:ℝ)-3)/2-θ*(n:ℝ)/(2*Real.log n)+3/2:=bound
       _≤(5*(n:ℝ)-3)/2-θ*(n:ℝ)/(2*Real.log n)+ε*(n:ℝ)/Real.log n:=add_le_add_right small _
       _=_:=by ring

end
end NoFourCircle.GeometricChords
