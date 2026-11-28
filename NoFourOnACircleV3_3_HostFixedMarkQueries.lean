import NoFourOnACircleV3_3_HostPhysicalQueries
import NoFourOnACircleV3_2_FixedMarkQueries

namespace NoFourCircle.HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots
open MomentVacancy TwoColourPopulation ThirdLayer.PopulationTransfer FirstSource FirstDirections PaperScale JointPattern
open SecondGraph SourceMatching RootTestVariance RowConditional RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

def markMask {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (j : E.population.Ω) : ℚ :=
  if I.toFinset⊆(HostTransfer.first E j).toFinset ∧ Q.toFinset⊆(HostTransfer.second E j).toFinset then 1 else 0

def observed {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (flag : E.population.Ω→Prop) : ℚ :=
  ∑j∈(HostTransfer.atoms E),if flag j then E.population.mass j*markMask E I Q j else 0

private theorem normalized_event {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (flag : E.population.Ω→Prop) :
    (∑j : E.population.Ω,(E.population.mass j:ℝ)*(if flag j then atomRead n (HostTransfer.first E j).toFinset (HostTransfer.second E j).toFinset I Q else 0)) =
      (n:ℝ)^(I.length+Q.length)*(observed E I Q flag:ℝ) := by
  unfold observed HostTransfer.atoms
  rw [Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases pos : 0<E.population.mass j
  · by_cases active : flag j <;> by_cases marks : I.toFinset⊆(HostTransfer.first E j).toFinset ∧ Q.toFinset⊆(HostTransfer.second E j).toFinset <;>
      simp [pos,active,marks,atomRead,markMask,mul_comm]
  · have z:=le_antisymm (le_of_not_gt pos) (E.population.nonneg j)
    rw [z]
    simp

private theorem with_old_union {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (flag : E.population.Ω→Prop) :
    (∑o∈(HostTransfer.atoms E),if flag o then E.population.mass o*event (HostTransfer.oldUnion E o) (I.toFinset∪Q.toFinset)*markMask E I Q o else 0)=observed E I Q flag := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases mark : I.toFinset⊆(HostTransfer.first E j).toFinset ∧ Q.toFinset⊆(HostTransfer.second E j).toFinset
  · have yes : I.toFinset∪Q.toFinset⊆HostTransfer.oldUnion E j:=Finset.union_subset_union mark.1 mark.2
    simp only [event,if_pos yes,mul_one]
  · simp [markMask,mark]

private theorem dirs_nz (r : ℕ) : ∀d∈(inventory r).toFinset,d≠(0,0) := by
  intro d hd eq
  have h:=dirs_nonzero (point d) (List.mem_map.mpr ⟨d,List.mem_toFinset.mp hd,rfl⟩ : point d∈dirs r)
  subst d
  exact h.elim (fun p=>p rfl) (fun p=>p rfl)

/-- Absolute normalized loss of the actual unfiltered probe query versus
its order-free regular event. -/
theorem actual_fixed_loss {c n host} (E : HostPopulation.Construction c n host) (αlo : 0≤E.α) (αhi : E.α≤1)
    (I Q : List Site) (A : List Axis) (small : 2*W E.H≤n)
    (cut : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001)
    (clean : ∀a∈A.toFinset,∀g∈ThirdLayer.LocalProbeLoss.physicalBase n a,¬ends g⊆I.toFinset∪Q.toFinset) :
      let T:=I.toFinset∪Q.toFinset
    let D:=(inventory (R n)).toFinset
    let U:=2*W E.H
    |observed E I Q (fun j=>occupiedAll n (heavyB (R n)) A.toFinset (tag E j)) -
      observed E I Q (fun j=>regularChoices n (heavyB (R n)) A.toFinset D T (tag E j))| ≤
      (4*(U/n)^T.card)/n*(A.toFinset.card*(T.card*(2*U+4*(1+D.card:ℚ)*U^2))+
        A.toFinset.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4)) := by
  let T:=I.toFinset∪Q.toFinset
  let D:=(inventory (R n)).toFinset
  have p : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have ml : 0≤E.μ := by unfold HostPopulation.Construction.α at αlo;exact nonneg_of_mul_nonneg_right αlo (by exact_mod_cast E.positive : (0:ℚ)<n)
  have nm : (n:ℚ)*E.μ≤1 := αhi
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans E.slack.1
  have h:=HostTransfer.physical_probe_regularization E ml nm hs T cut cut (heavyB (R n)) D (dirs_nz _)
    A.toFinset clean (markMask E I Q) 1 zero_le_one
    (fun j _=>by unfold markMask;split <;> norm_num) small
  dsimp only at h ⊢
  rw [one_mul,with_old_union E I Q,with_old_union E I Q] at h
  exact h

private theorem mark_count {n r} (I Q : List Site) (di : I.Nodup) (dq : Q.Nodup)
    (ok : PaperCompatible n r (markSet I) (markSet Q)) : (I.toFinset∪Q.toFinset).card=I.length+Q.length := by
  have dis : Disjoint I.toFinset Q.toFinset := Finset.disjoint_left.mpr (fun x hx hq=>
    Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) (List.mem_toFinset.mp hx)))
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=point) (List.mem_toFinset.mp hq))))
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup di,List.toFinset_card_of_nodup dq]

/-- Complete physical-to-independent comparison after the line marks
have been fixed. Neither side assumes independence of actual query
vacancies, and no height-dependent factor multiplies the pattern error. -/
theorem fixed_mark_queries {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (I Q : List Site) (A : List Axis)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (di : I.Nodup) (dq : Q.Nodup) (da : A.Nodup)
    (ok : PaperCompatible n (R n) (markSet I) (markSet Q)) (vacant : freeAxes n (R n) I Q A)
    (inI : ∀x∈I,point x∈host) (inQ : ∀y∈Q,point y∈host)
    (dim : I.length+Q.length+2*A.length≤R n) (small : 2*W E.H≤n)
    (cut : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001)
    (clean : ∀a∈A.toFinset,∀g∈ThirdLayer.LocalProbeLoss.physicalBase n a,¬ends g⊆I.toFinset∪Q.toFinset) :
      let D:=(inventory (R n)).toFinset
    let t:=I.length+Q.length
    let q:=A.length
    let U:=2*W E.H
    let L:=HostProbe.leading n host E.H E.α E.β I Q
    let w:=HostProbe.chordWeight n host E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    |(n:ℝ)^t*(observed E I Q (fun j=>occupiedAll n (heavyB (R n)) A.toFinset (tag E j)):ℝ)-
      ((L*independent (physicalBase n host) w A:ℚ):ℝ)| ≤
      ((4*U^t/n*(q*(t*(2*U+4*(1+D.card:ℚ)*U^2))+
        A.toFinset.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4)):ℚ):ℝ)+
      envelope n E.H (t+2*q)+
      ((|L| *((4*(1+D.card:ℚ)*E.H/n)*q*(t+2*q)*E.H^q):ℚ):ℝ) := by
  let T:=I.toFinset∪Q.toFinset
  let D:=(inventory (R n)).toFinset
  let t:=I.length+Q.length
  let q:=A.length
  let U:=2*W E.H
  let w:=HostProbe.chordWeight n host E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
  let L:=HostProbe.leading n host E.H E.α E.β I Q
  let f:=fun j=>occupiedAll n (heavyB (R n)) A.toFinset (tag E j)
  let g:=fun j=>regularChoices n (heavyB (R n)) A.toFinset D T (tag E j)
  let factor:=(q*(t*(2*U+4*(1+D.card:ℚ)*U^2))+A.toFinset.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4))
  let B:=physicalBase n host
  let outer:=(4*(1+D.card:ℚ)*E.H/n)*q*(t+2*q)*E.H^q
  have hc : T.card=t:=mark_count I Q di dq ok
  have ac : A.toFinset.card=q:=List.toFinset_card_of_nodup da
  have p : (n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt E.positive)
  have loss:=actual_fixed_loss E ai.1 ai.2 I Q A small cut clean
  change |observed E I Q f-observed E I Q g|≤4*(U/n)^T.card/n*(A.toFinset.card*(T.card*(2*U+4*(1+D.card:ℚ)*U^2))+
      A.toFinset.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4)) at loss
  rw [hc,ac] at loss
  have loss' := mul_le_mul_of_nonneg_left loss (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) t)
  change (n:ℚ)^t*|observed E I Q f-observed E I Q g|≤(n:ℚ)^t*(4*(U/n)^t/n*factor) at loss'
  rw [show (n:ℚ)^t*(4*(U/n)^t/n*factor)=4*U^t/n*factor by rw [div_pow];field_simp] at loss'
  let x:=(n:ℝ)^t*(observed E I Q f:ℝ)
  let y:=(n:ℝ)^t*(observed E I Q g:ℝ)
  let z:=((L*regular B w D T A:ℚ):ℝ)
  let u:=((L*independent B w A:ℚ):ℝ)
  have xy : |x-y|≤((4*U^t/n*factor:ℚ):ℝ) := by
    dsimp [x,y];rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) t)]
    exact_mod_cast loss'
  have yz:=physical_regular E law slot off I Q A axes di dq da ok vacant inI inQ dim
  dsimp only at yz
  rw [regular_integral E _ I Q A da,normalized_event] at yz
  change |y-z|≤envelope n E.H (t+2*q) at yz
  have zr:=paper_formal_loss n E.positive host E.H E.α E.β E.width ai bi (fun a=>point (direction (R n) (slot a)))
    (heavyB (R n)) D (dirs_nz _) T A
  change |independent B w A-regular B w D T A|≤(4*(1+D.card:ℚ)*E.H/n)*q*(T.card+2*q)*E.H^q at zr
  rw [hc,abs_sub_comm] at zr
  have zu : |z-u|≤((|L| *outer:ℚ):ℝ) := by
    have cc:=mul_le_mul_of_nonneg_left zr (abs_nonneg L)
    dsimp only [z,u];rw [←Rat.cast_sub,←mul_sub,←Rat.cast_abs,abs_mul]
    exact (Rat.cast_le (K:=ℝ)).mpr cc
  change |x-u|≤((4*U^t/n*factor:ℚ):ℝ)+envelope n E.H (t+2*q)+((|L| *outer:ℚ):ℝ)
  exact (abs_sub_le x y u).trans ((add_le_add xy ((abs_sub_le y z u).trans (add_le_add yz zu))).trans_eq (add_assoc ..).symm)


end
end NoFourCircle.HostProbe
