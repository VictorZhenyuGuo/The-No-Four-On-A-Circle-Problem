import NoFourOnACircleV3_2_RegularProbeSum
import NoFourOnACircleV3_2_ProbeCompatible
import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_TwoLayerTheorem

namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale TwoAxisRoots
open AxisVacancy PopulationTransfer RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

def measured {c n} (E : Construction c n) (I Q : List Site) : ℝ :=
  (n:ℝ)^(I.length+Q.length)*(E.prob (I.map point) (Q.map point):ℝ)

/-- Actual Section 3 normalized inclusion probabilities, summed over
all regular probes, agree with the factored K-weighted reference.
The number of queries does not multiply the Section 3 error. -/
theorem physical_readout {c n} (E : Construction c n) (law : PatternLaw E)
    (base : Axis→Finset Chord) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (size : ∀a,(base a).card≤n^2)
    (find : ∀a,∀g∈base a,ProbeGraph.axisOf g.1 g.2=a)
    (realize : ∀a,∀g∈base a,(point g.1,point g.2)∈AxisAssignments.pairs n (point (direction (R n) (slot a))) (off a))
    (I Q : List Site) (A : List Axis) (di : I.Nodup) (dq : Q.Nodup) (da : A.Nodup)
    (compat : PaperCompatible n (R n) (markSet I) (markSet Q)) (vacant : freeAxes n (R n) I Q A)
    (cap : I.length+Q.length+2*A.length≤R n) :
    let D:=(inventory (R n)).toFinset
    let weight:=chordWeight n E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    |readout n base D (measured E) I Q A-
      ((LocalProbeLoss.leading n E.H E.α E.β I Q*regular base weight D (I.toFinset∪Q.toFinset) A:ℚ):ℝ)|≤
      envelope n E.H (I.length+Q.length+2*A.length) := by
  let k:=I.length+Q.length+2*A.length
  let r:=R n
  let D:=(inventory r).toFinset
  let P (X Y : List Site) (Z : List Axis):=X.Nodup ∧ Y.Nodup ∧ Z.Nodup ∧ PaperCompatible n r (markSet X) (markSet Y) ∧
    freeAxes n r X Y Z ∧ X.length+Y.length+2*Z.length=k
  have eq:=regular_leading n r E.window.positiveR E.H E.α E.β base slot off realize I Q A
  dsimp only
  rw [←eq]
  apply readout_stability n E.positive base size D P _ _ _ _ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) _ I Q A ⟨di,dq,da,compat,vacant,rfl⟩
  · intro X Y a as init g hg good
    obtain ⟨dx,dy,dz,legal,unforced,len⟩:=init
    have pair:=ReflectionCount.pair_mem (realize a g hg)
    obtain ⟨ex,free,old,new⟩:=regular_extension X Y as a g (fun f=>pair.2.2.1 (congrArg point f.symm))
      (List.mem_toFinset.mpr pair.1) (List.mem_toFinset.mpr pair.2.1) (find a g hg) (List.nodup_cons.mp dz).1 legal unforced good
    exact ⟨List.nodup_cons.mpr ⟨old,dx⟩,List.nodup_cons.mpr ⟨new,dy⟩,(List.nodup_cons.mp dz).2,ex,free,by simp only [List.length_cons] at len ⊢;omega⟩
  · intro X Y init
    obtain ⟨dx,dy,_,legal,_,len⟩:=init
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at len
    have z:=law (X.map point) (Y.map point) (dx.map point_inj) (dy.map point_inj) (by simp only [List.length_map,len]; exact cap)
    change PaperCompatible n (R n) (X.map point).toFinset (Y.map point).toFinset at legal
    rw [if_pos legal] at z
    simp only [List.length_map] at z
    unfold measured LocalProbeLoss.leading
    have real_len : (X.length:ℝ)+Y.length=I.length+Q.length+2*(A.length:ℝ):=by exact_mod_cast len
    push_cast at z ⊢
    rw [←real_len]
    exact z

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
