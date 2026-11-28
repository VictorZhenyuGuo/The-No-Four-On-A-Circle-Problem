import NoFourOnACircleV3_3_ArithmeticTriangleData

/-! # Counting fibres of the triangle normalization map -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- Fixing δ and the three integer contents leaves a uniformly bounded
primitive-pair counting problem. -/
theorem triangle_parameter_fiber_count {ι : Type*} (S : Finset ι)
    (p q : ι → GaussianInt) (injective : Function.Injective (fun i => (p i,q i)))
    (data : ∀ i,TriangleData (p i) (q i)) (R : ℕ)
    (bounds : ∀ i∈S,gaussianNorm (p i)≤R^2 ∧ gaussianNorm (q i-p i)≤R^2)
    (k : TriangleKey) :
    (S.filter (fun i => (data i).key=k)).card*k.weight≤46660*R^4 := by
  classical
  let F := S.filter (fun i => (data i).key=k)
  let encode : ι → GaussianPair := fun i => ((data i).u,(data i).v)
  let P := F.image encode
  change F.card*k.weight≤46660*R^4
  by_cases ne : F.Nonempty
  · obtain ⟨i₀,hi₀⟩ := ne
    have kfacts : 0<k.c₁ ∧ 0<k.c₂ ∧ 0<k.c₃ ∧ k.δ≠0 ∧
        IsCoprime (k.c₁:GaussianInt) (k.c₂:GaussianInt) ∧
        IsCoprime (k.c₃:GaussianInt) (k.c₂:GaussianInt) := by
      have key := (Finset.mem_filter.mp hi₀).2
      cases key
      exact ⟨(data i₀).c₁_pos,(data i₀).c₂_pos,(data i₀).c₃_pos,(data i₀).δ_ne,
        (data i₀).left_coprime,(data i₀).right_coprime⟩
    let L := k.c₁^2*gaussianNorm k.δ
    let M := k.c₃^2*gaussianNorm k.δ
    have np : 0<gaussianNorm k.δ := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr kfacts.2.2.2.1)
    have lp : 0<L := Nat.mul_pos (pow_pos kfacts.1 _) np
    have mp : 0<M := Nat.mul_pos (pow_pos kfacts.2.2.1 _) np
    have props (w : GaussianPair) (hw : w∈P) :
        IsCoprime w.1 w.2 ∧
        (k.c₂:GaussianInt)∣(k.c₁:GaussianInt)*w.1+(k.c₃:GaussianInt)*w.2 ∧
        gaussianArea w.1 w.2≠0 ∧
        (L*gaussianNorm w.1≤R^2 ∧ M*gaussianNorm w.2≤R^2) := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hs,key⟩ := Finset.mem_filter.mp hi
      cases key
      exact ⟨(data i).primitive,(data i).congruence,(data i).area_ne,
        (data i).norm_bounds R (bounds i hs).1 (bounds i hs).2⟩
    have ei : Set.InjOn encode F := by
      intro i hi j hj eq
      have ki := (Finset.mem_filter.mp hi).2
      have kj := (Finset.mem_filter.mp hj).2
      have recovered := TriangleData.reconstruction (data i) (data j) (ki.trans kj.symm)
        (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      exact injective (Prod.ext recovered.1 recovered.2)
    have cards : P.card=F.card := Finset.card_image_of_injOn ei
    have count := scaled_primitive_triangle_count P (fun w hw => (props w hw).1)
      k.c₁ k.c₃ k.c₂ kfacts.2.1 kfacts.2.2.2.2.1 kfacts.2.2.2.2.2
      (fun w hw => (props w hw).2.1) (fun w hw => (props w hw).2.2.1)
      R L M lp mp (fun w hw => (props w hw).2.2.2)
    rw [cards] at count
    convert count using 1
    dsimp [L,M,TriangleKey.weight]
    ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end
end NoFourCircle.Arithmetic
