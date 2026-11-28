import NoFourOnACircleV3_3_DiagonalLabels

namespace NoFourCircle.DiagonalOverview
open RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

/-- All available labels in a square board, with their exact endpoints. -/
theorem available_diagonal_labels (n : ℕ) (hn : 2 ≤ n) :
    diagonalLabels (squarePoints n).toFinset = Finset.Icc (1:ℤ) (2*(n:ℤ)-3) := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨board,ne,par⟩ := Finset.mem_filter.mp hpq
    obtain ⟨pb,qb⟩ := Finset.mem_product.mp board
    change p≠q at ne
    have pbox : 0≤p.x ∧ p.x<(n:ℤ) ∧ 0≤p.y ∧ p.y<(n:ℤ) :=
      mem_rectanglePoints_iff.mp (List.mem_toFinset.mp pb)
    have qbox : 0≤q.x ∧ q.x<(n:ℤ) ∧ 0≤q.y ∧ q.y<(n:ℤ) :=
      mem_rectanglePoints_iff.mp (List.mem_toFinset.mp qb)
    have along : q.y-p.y=q.x-p.x := by simpa [parallel,JointPattern.Grid.dir] using par
    have nx : p.x≠q.x := by
      intro ex
      apply ne
      cases p; cases q
      dsimp only at ex along
      congr; omega
    apply Finset.mem_Icc.mpr
    dsimp [diagonalLabel]
    omega
  · intro hk
    obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp hk
    let a : ℤ := max 0 (k-(n:ℤ)+1)
    let b : ℤ := k-1-a
    have bounds : 0≤a ∧ a≤(n:ℤ)-2 ∧ 0≤b ∧ b≤(n:ℤ)-2 := by
      dsimp [a,b]
      by_cases h : 0≤k-(n:ℤ)+1
      · rw [max_eq_right h]; omega
      · rw [max_eq_left (by omega : k-(n:ℤ)+1≤0)]; omega
    let p : GridPoint := ⟨a,b⟩
    let q : GridPoint := ⟨a+1,b+1⟩
    have pb : p∈(squarePoints n).toFinset :=
      List.mem_toFinset.mpr (mem_rectanglePoints_iff.mpr (by dsimp [p]; omega))
    have qb : q∈(squarePoints n).toFinset :=
      List.mem_toFinset.mpr (mem_rectanglePoints_iff.mpr (by dsimp [q]; omega))
    have ne : p≠q := by intro eq; have := congrArg GridPoint.x eq; dsimp [p,q] at this; omega
    have par : parallel (JointPattern.Grid.dir .rising) p q := by
      simp [parallel,JointPattern.Grid.dir,p,q]
    refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨pb,qb⟩,ne,par⟩,?_⟩
    dsimp [diagonalLabel,p,q,b]
    omega

/-- In particular the number described as 2n+O(1) is exactly 2n-3. -/
theorem available_diagonal_card (n : ℕ) (hn : 2 ≤ n) :
    (diagonalLabels (squarePoints n).toFinset).card=2*n-3 := by
  rw [available_diagonal_labels n hn,Int.card_Icc]
  omega

end
end NoFourCircle.DiagonalOverview
