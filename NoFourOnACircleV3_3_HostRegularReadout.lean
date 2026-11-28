import NoFourOnACircleV3_3_HostFormalProbeLoss
import NoFourOnACircleV3_3_HostTransfer
import NoFourOnACircleV3_2_PaperRegularReadout

namespace NoFourCircle.HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots
open FirstDirections FirstSource MomentVacancy HostPopulation TwoColourPopulation PaperScale RootTestGeometry ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The leading coefficient already contains the frozen rank factors of
all specified old line marks. -/
def leading (n : ℕ) (host : Finset GridPoint) (H α β : ℚ) (I Q : List Site) : ℚ :=
  α^I.length*β^Q.length*HostAverage.kernels n host H (I.map point) (Q.map point)

/-- Summing the actual normalized Section 3 leading coefficient over
the regular branches gives the restricted independent reference sum
exactly, with the original K at each new root. -/
theorem regular_leading (n r : ℕ) (host : Finset GridPoint) (rp : 1≤r) (H α β : ℚ)
    (base : Axis→Finset Chord) (slot : Axis→SecondGraph.Dir r) (off : Axis→ℤ)
    (realize : ∀a,∀g∈base a,(point g.1,point g.2)∈AxisAssignments.pairs n (point (direction r (slot a))) (off a))
    (I Q : List Site) (A : List Axis) :
    readout n base (inventory r).toFinset (fun X Y=>(leading n host H α β X Y:ℝ)) I Q A =
      ((leading n host H α β I Q *regular base (chordWeight n host H α β (fun a=>point (direction r (slot a))))
        (inventory r).toFinset (I.toFinset∪Q.toFinset) A : ℚ):ℝ) := by
  let D:=(inventory r).toFinset
  let weight:=chordWeight n host H α β (fun a=>point (direction r (slot a)))
  induction A generalizing I Q with
  | nil => simp [readout,regular]
  | cons a as ih =>
    rw [readout,regular,Finset.mul_sum,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro g hg
    by_cases bad : nearPins D (I.toFinset∪Q.toFinset) g
    · simp only [D] at bad
      rw [if_pos bad,if_pos bad,mul_zero,Rat.cast_zero]
    · simp only [D] at bad
      rw [if_neg bad,if_neg bad,ih,marks_next]
      have kern:=actual_kernel_step host rp (slot a) (off a) H I Q g (realize a g hg) bad
      unfold leading chordWeight
      rw [kern]
      simp only [List.length_cons,pow_succ]
      push_cast
      ring

def measured {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) : ℝ :=
  (n:ℝ)^(I.length+Q.length)*(E.prob (I.map point) (Q.map point):ℝ)

/-- Actual Section 3 normalized inclusion probabilities, summed over
all regular probes, agree with the factored K-weighted reference.
The number of queries does not multiply the Section 3 error. -/
theorem physical_readout {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (base : Axis→Finset Chord) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (size : ∀a,(base a).card≤n^2)
    (find : ∀a,∀g∈base a,ProbeGraph.axisOf g.1 g.2=a)
    (realize : ∀a,∀g∈base a,(point g.1,point g.2)∈AxisAssignments.pairs n (point (direction (R n) (slot a))) (off a))
    (inh : ∀a,∀g∈base a,point g.1∈host ∧ point g.2∈host)
    (I Q : List Site) (A : List Axis) (di : I.Nodup) (dq : Q.Nodup) (da : A.Nodup)
    (compat : PaperCompatible n (R n) (markSet I) (markSet Q)) (vacant : freeAxes n (R n) I Q A)
    (inI : ∀x∈I,point x∈host) (inQ : ∀y∈Q,point y∈host)
    (cap : I.length+Q.length+2*A.length≤R n) :
    let D:=(inventory (R n)).toFinset
    let weight:=HostProbe.chordWeight n host E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    |readout n base D (measured E) I Q A-
      ((HostProbe.leading n host E.H E.α E.β I Q*regular base weight D (I.toFinset∪Q.toFinset) A:ℚ):ℝ)|≤
      envelope n E.H (I.length+Q.length+2*A.length) := by
  let k:=I.length+Q.length+2*A.length
  let r:=R n
  let D:=(inventory r).toFinset
  let P (X Y : List Site) (Z : List Axis):=X.Nodup ∧ Y.Nodup ∧ Z.Nodup ∧ PaperCompatible n r (markSet X) (markSet Y) ∧
    freeAxes n r X Y Z ∧ X.length+Y.length+2*Z.length=k ∧ (∀x∈X,point x∈host) ∧ (∀y∈Y,point y∈host)
  have eq:=regular_leading n r host E.window.positiveR E.H E.α E.β base slot off realize I Q A
  dsimp only
  rw [←eq]
  apply readout_stability n E.positive base size D P _ _ _ _ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) _ I Q A ⟨di,dq,da,compat,vacant,rfl,inI,inQ⟩
  · intro X Y a as init g hg good
    obtain ⟨dx,dy,dz,legal,unforced,len,hx,hy⟩:=init
    have pair:=ReflectionCount.pair_mem (realize a g hg)
    obtain ⟨ex,free,old,new⟩:=regular_extension X Y as a g (fun f=>pair.2.2.1 (congrArg point f.symm))
      (List.mem_toFinset.mpr pair.1) (List.mem_toFinset.mpr pair.2.1) (find a g hg) (List.nodup_cons.mp dz).1 legal unforced good
    refine ⟨List.nodup_cons.mpr ⟨old,dx⟩,List.nodup_cons.mpr ⟨new,dy⟩,(List.nodup_cons.mp dz).2,ex,free,(by simp only [List.length_cons] at len ⊢;omega),?_,?_⟩
    · intro x h;rcases List.mem_cons.mp h with rfl|h;exact (inh a g hg).1;exact hx x h
    · intro y h;rcases List.mem_cons.mp h with rfl|h;exact (inh a g hg).2;exact hy y h
  · intro X Y init
    obtain ⟨dx,dy,_,legal,_,len,hx,hy⟩:=init
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at len
    have z:=law (X.map point) (Y.map point) (dx.map point_inj) (dy.map point_inj) (by simp only [List.length_map,len]; exact cap)
    change PaperCompatible n (R n) (X.map point).toFinset (Y.map point).toFinset at legal
    rw [if_pos ⟨legal,(by rintro x h;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp h;exact hx y hy),(by rintro x h;obtain ⟨y,hx,rfl⟩:=List.mem_map.mp h;exact hy y hx)⟩] at z
    simp only [List.length_map] at z
    unfold measured HostProbe.leading
    have real_len : (X.length:ℝ)+Y.length=I.length+Q.length+2*(A.length:ℝ):=by exact_mod_cast len
    push_cast at z ⊢
    rw [←real_len]
    exact z

end
end NoFourCircle.HostProbe
