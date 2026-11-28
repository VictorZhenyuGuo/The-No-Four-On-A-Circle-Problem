import NoFourOnACircleV3_3_PaperTheorems
import NoFourOnACircleV3_2_EuclideanSemantics

/-! # Literal uniform rectangle and empty-row conclusions of Section 8 -/
namespace NoFourCircle.PaperStatements
open Filter SquareDeletion JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The finite rectangle estimate holds for every m≥2, uniformly in n≥m. -/
theorem rectangle_rate_all_m : ∃C : ℝ,0<C ∧ ∀m : ℕ,2≤m → ∀n : ℕ,m≤n →
    0≤(rectangleUpper n m:ℝ)-(rectF n m:ℝ) ∧
    (rectangleUpper n m:ℝ)-(rectF n m:ℝ)≤C*m/Real.log m := by
  obtain ⟨C,cp,N,rate⟩:=rectangle_rate
  let M:=max N 2
  let D:=C+3*Real.log (M:ℝ)+1
  have mp : (1:ℝ)≤M:=by exact_mod_cast (show 1≤M by dsimp [M];omega)
  have ln : 0≤Real.log (M:ℝ):=Real.log_nonneg mp
  have dc : C≤D:=by dsimp [D];linarith only [ln]
  have dlog : 3*Real.log (M:ℝ)≤D:=by dsimp [D];linarith only [cp]
  refine ⟨D,by dsimp [D];linarith only [cp,ln],?_⟩
  intro m hm n mn
  have lp : 0<Real.log m:=Real.log_pos (by exact_mod_cast (show 1<m by omega))
  have upper : rectF n m≤rectangleUpper n m:=rectF_upper (hm.trans mn)
  have non : 0≤(rectangleUpper n m:ℝ)-(rectF n m:ℝ):=sub_nonneg.mpr (by exact_mod_cast upper)
  refine ⟨non,?_⟩
  by_cases large : N≤m
  · exact (rate m large n mn).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dc (Nat.cast_nonneg m)) lp.le)
  · have mM : (m:ℝ)≤M:=by exact_mod_cast (show m≤M by dsimp [M];omega)
    have logle:=Real.log_le_log (by exact_mod_cast (show 0<m by omega)) mM
    have cap : (rectangleUpper n m:ℝ)-(rectF n m:ℝ)≤3*m := by
      have h : rectangleUpper n m≤3*m:=Nat.min_le_left ..
      have lift : (rectangleUpper n m:ℝ)≤3*m:=by exact_mod_cast h
      linarith only [lift,Nat.cast_nonneg (α:=ℝ) (rectF n m)]
    apply (le_div_iff₀ lp).mpr
    calc
      _ ≤ (3*(m:ℝ))*Real.log m:=mul_le_mul_of_nonneg_right cap lp.le
      _ ≤ (3*(m:ℝ))*Real.log (M:ℝ):=mul_le_mul_of_nonneg_left logle (by positivity)
      _ ≤ D*m:=by nlinarith only [mul_le_mul_of_nonneg_right dlog (Nat.cast_nonneg m)]

/-- The literal line-capacity condition bounds an admissible set by three
points per occupied row, without requiring consecutive available rows. -/
theorem admissible_row_capacity (X : List GridPoint) (legal : IsAdmissible X) :
    X.length≤3*occupiedRows X := by
  let Y:=(distinctCoordinates (X.map GridPoint.y)).toFinset
  let fibre (y : ℤ):=X.toFinset.filter (fun p=>p.y=y)
  have each (y : ℤ) : (fibre y).card≤3 := by
    have h:=(EuclideanSemantics.admissible_iff_capacity X).mp legal
    have cap:=h.2.1 0 1 (y:ℝ) (by right;norm_num)
    have eq : X.toFinset.filter (EuclideanSemantics.OnRealLine 0 1 (y:ℝ))=fibre y := by
      ext p;simp [fibre,EuclideanSemantics.OnRealLine]
    rwa [eq] at cap
  have cover : Y.biUnion fibre=X.toFinset := by
    ext p
    simp only [Finset.mem_biUnion,Finset.mem_filter,List.mem_toFinset,fibre]
    constructor
    · rintro ⟨_,_,h,_⟩;exact h
    · intro hp
      exact ⟨p.y,List.mem_toFinset.mpr ((mem_distinctCoordinates _).mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)),hp,rfl⟩
  have bound:=Finset.card_biUnion_le_card_mul Y fibre 3 (fun y _=>each y)
  rw [cover,List.toFinset_card_of_nodup legal.1] at bound
  have yc : Y.card=occupiedRows X:=List.toFinset_card_of_nodup (distinctCoordinates_nodup _)
  rw [yc] at bound
  omega

theorem empty_rows_upper {n t : ℕ} (hn : 2≤n) (ht : t≤n) :
    (E n t:ℝ)≤rectangleLeading n (n-t) := by
  obtain ⟨X,_,legal,rows,size⟩:=E_spec ht
  have cap:=admissible_row_capacity X legal
  have row : E n t≤3*(n-t):=by omega
  have chord:=E_upper hn ht
  have tcast : ((n-t:ℕ):ℝ)=(n:ℝ)-t:=by exact Nat.cast_sub ht
  unfold rectangleLeading
  apply le_min
  · exact_mod_cast row
  · have h : 2*(E n t:ℝ)+3*t+3≤5*n:=by exact_mod_cast chord
    rw [tcast];linarith only [h]

private theorem append_rows (n y a b : ℕ) :
    gridRowsFrom n y (a+b)=gridRowsFrom n y a++gridRowsFrom n (y+a) b := by
  induction a generalizing y with
  | zero=>simp [gridRowsFrom]
  | succ a ih=>
    rw [Nat.succ_add]
    simp only [gridRowsFrom,List.append_assoc,ih]
    rw [show y+1+a=y+(a+1) by omega]

private theorem row_leading (n m : ℕ) (np : 0<n) :
    min (3*(((n*m:ℕ):ℝ)/(n:ℝ)^2)) (1+3*(((n*m:ℕ):ℝ)/(n:ℝ)^2)/2)*(n:ℝ)=rectangleLeading n m := by
  have nr : (0:ℝ)<n:=by exact_mod_cast np
  rw [min_mul_of_nonneg _ _ nr.le]
  unfold rectangleLeading
  congr 1 <;> push_cast <;> field_simp

/-- The empty-row estimate is uniform in t and in the choice of prescribed
rows, including the endpoint where all rows are empty. -/
theorem empty_rows_rate : ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n≥N,∀t : ℕ,t≤n →
    (0≤rectangleLeading n (n-t)-(E n t:ℝ) ∧
      rectangleLeading n (n-t)-(E n t:ℝ)≤C*n/Real.log n) ∧
    ∀B : List GridPoint,PrescribedRowHost n t B →
      0≤rectangleLeading n (n-t)-(hostMaximum B:ℝ) ∧
      rectangleLeading n (n-t)-(hostMaximum B:ℝ)≤C*n/Real.log n := by
  obtain ⟨C,cp,N,rate⟩:=HostTheorem.host_rate
  refine ⟨C,cp,max N 2,?_⟩
  intro n hn t ht
  have n2 : 2≤n:=(le_max_right N 2).trans hn
  have np : 0<n:=by omega
  have upper:=empty_rows_upper n2 ht
  have every (B : List GridPoint) (sub : B.Sublist (squarePoints n)) (len : B.length=n*(n-t)) :
      rectangleLeading n (n-t)-C*n/Real.log n≤(hostMaximum B:ℝ) := by
    have h:=rate n ((le_max_left N 2).trans hn) B sub
    dsimp only at h
    rw [len] at h
    have leading:=row_leading n (n-t) np
    rwa [leading] at h
  have prescribed (B) (h : PrescribedRowHost n t B) := every B h.1 h.2.1
  have sub : (rectanglePoints n (n-t)).Sublist (squarePoints n) := by
    have eq:=append_rows n 0 (n-t) t
    have e : squarePoints n=rectanglePoints n (n-t)++gridRowsFrom n (n-t) t:=by
      simpa [squarePoints,rectanglePoints,Nat.sub_add_cancel ht] using eq
    rw [e];exact List.sublist_append_left ..
  have low:=every (rectanglePoints n (n-t)) sub (by rw [length_rectanglePoints,Nat.mul_comm])
  have toE : (rectF n (n-t):ℝ)≤E n t:=by exact_mod_cast rectF_le_E ht
  constructor
  · exact ⟨sub_nonneg.mpr upper,by change _≤(rectF n (n-t):ℝ) at low;linarith only [low,toE]⟩
  · intro B h
    have u : (hostMaximum B:ℝ)≤E n t:=by exact_mod_cast prescribed_le_E h
    exact ⟨sub_nonneg.mpr (u.trans upper),by linarith only [prescribed B h]⟩

end
end NoFourCircle.PaperStatements
