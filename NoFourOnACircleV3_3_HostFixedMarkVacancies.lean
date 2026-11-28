import NoFourOnACircleV3_3_HostFixedMarkQueries

namespace NoFourCircle.HostProbe
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots
open TwoColourPopulation MomentVacancy ThirdLayer.PopulationTransfer FirstSource FirstDirections PaperScale
open SecondGraph RootTestVariance RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The geometrical vacancy is evaluated once per distinct physical axis. -/
def vacancyMass {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (A : Finset Axis) : ℚ :=
  ∑j∈(HostTransfer.atoms E),(E.population.mass j*markMask E I Q j)*∏a∈A,vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a

private theorem inclusion_exclusion {k : Type*} [Field k] (A : Finset Axis) (p : Axis→k) :
    (∏a∈A,(1-p a))=∑S∈A.powerset,(-1:k)^S.card*(∏a∈S,p a) := by
  simp only [sub_eq_add_neg,Finset.prod_one_add,Finset.prod_neg]

private theorem product_gate (S : Finset Axis) (P : Axis→Prop) :
    (∏a∈S,if P a then (1:ℚ) else 0)=if ∀a∈S,P a then 1 else 0 := by
  by_cases all : ∀a∈S,P a
  · rw [if_pos all];exact Finset.prod_eq_one (fun i hi=>if_pos (all i hi))
  · rw [if_neg all]
    push_neg at all
    obtain ⟨a,ha,h⟩:=all
    exact Finset.prod_eq_zero ha (if_neg h)

private theorem occupancy_character {c n host} (E : HostPopulation.Construction c n host) (j : E.population.Ω) (a : Axis) :
    occupied (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a ↔ ∃g∈ThirdLayer.LocalProbeLoss.physicalBase n a,tag E j g := by
  rw [occupied_iff_chord]
  constructor
  · rintro ⟨u,hu,v,hv,diff,along,pq⟩
    exact ⟨(u,v),(mem_pairs ..).mpr ⟨HostTransfer.first_in_grid E j _ hu,HostTransfer.second_in_grid E j _ hv,diff,along,pq⟩,hu,hv⟩
  · rintro ⟨g,mem,old,new⟩
    exact ⟨g.1,old,g.2,new,((mem_pairs ..).mp mem).2.2⟩

theorem vacancy_expansion {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (A : Finset Axis) :
      vacancyMass E I Q A=∑S∈A.powerset,(-1:ℚ)^S.card*observed E I Q (fun j=>occupiedAll n (heavyB (R n)) S (tag E j)) := by
  let existsChord (j) (a : Axis):=∃g∈ThirdLayer.LocalProbeLoss.physicalBase n a,tag E j g
  let present (j) (a : Axis):=@ite ℚ (existsChord j a) (Classical.propDecidable _) 1 0
  have one (j) (a) : vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a=1-present j a := by
    unfold ThirdLayer.vacancy present
    by_cases h : existsChord j a
    · rw [if_pos ((occupancy_character E j a).mpr h),if_pos h];norm_num
    · rw [if_neg (fun e=>h ((occupancy_character E j a).mp e)),if_neg h];norm_num
  unfold vacancyMass observed
  dsimp only
  change (∑j∈(HostTransfer.atoms E),(E.population.mass j*markMask E I Q j)*∏a∈A,vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a)=_
  simp only [one,inclusion_exclusion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro j _
  have gate:=product_gate S (existsChord j)
  change (E.population.mass j*markMask E I Q j)*((-1:ℚ)^S.card*(∏a∈S,present j a))=_
  by_cases h : occupiedAll n (heavyB (R n)) S (tag E j)
  · have yes : ∀a∈S,existsChord j a:=h
    rw [if_pos yes] at gate
    rw [show (∏a∈S,present j a)=1 from gate,if_pos h]
    ring
  · have no : ¬∀a∈S,existsChord j a:=h
    rw [if_neg no] at gate
    rw [show (∏a∈S,present j a)=0 from gate,if_neg h]
    ring

private theorem product_of_list (base : Axis→Finset Chord) (w : Axis→Chord→ℚ) (A : Finset Axis) :
    independent base w A.toList=(∏a∈A,∑g∈base a,w a g) := by
  have fold (l : List Axis) : independent base w l=(l.map (fun a=>∑g∈base a,w a g)).prod := by
    induction l with
    | nil => rfl
    | cons a as ih => rw [independent,ih,List.map_cons,List.prod_cons]
  rw [fold]
  exact A.prod_map_toList _

def queryError {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (S : Finset Axis) : ℝ :=
  let D:=(inventory (R n)).toFinset
  let t:=I.length+Q.length
  let q:=S.card
  let U:=2*W E.H
  let L:=HostProbe.leading n host E.H E.α E.β I Q
  ((4*U^t/n*(q*(t*(2*U+4*(1+D.card:ℚ)*U^2))+S.offDiag.card*(4*U^3+8*(1+D.card:ℚ)*U^4)):ℚ):ℝ)+
    envelope n E.H (t+2*q)+((|L| *((4*(1+D.card:ℚ)*E.H/n)*q*(t+2*q)*E.H^q):ℚ):ℝ)

/-- Arbitrary labels and an arbitrary family of shared vacant axes.
The discrepancy is the sum of the explicitly computed subset errors. -/
theorem fixed_mark_vacancies {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (I Q : List Site) (A : Finset Axis)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (di : I.Nodup) (dq : Q.Nodup) (ok : PaperCompatible n (R n) (markSet I) (markSet Q))
    (free : freeAxes n (R n) I Q A.toList) (dim : I.length+Q.length+2*A.card≤R n)
    (inI : ∀x∈I,point x∈host) (inQ : ∀y∈Q,point y∈host)
    (small : 2*W E.H≤n) (cut : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001)
    (clean : ∀a∈A,∀g∈ThirdLayer.LocalProbeLoss.physicalBase n a,¬ends g⊆I.toFinset∪Q.toFinset) :
    let w:=HostProbe.chordWeight n host E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    let L:=HostProbe.leading n host E.H E.α E.β I Q
    |(n:ℝ)^(I.length+Q.length)*(vacancyMass E I Q A:ℝ)-
      ((L*(∏a∈A,(1-(∑g∈physicalBase n host a,w a g))):ℚ):ℝ)| ≤ ∑S∈A.powerset,queryError E I Q S := by
  intro w L
  let t:=I.length+Q.length
  let actual (S : Finset Axis):=observed E I Q (fun j=>occupiedAll n (heavyB (R n)) S (tag E j))
  let model (S : Finset Axis):=L*(∏a∈S,∑g∈physicalBase n host a,w a g)
  have term (S) (hs : S∈A.powerset) : |(n:ℝ)^t*(actual S:ℝ)-(model S:ℝ)|≤queryError E I Q S := by
    have sub:=Finset.mem_powerset.mp hs
    have law':=fixed_mark_queries E law ai bi slot off I Q S.toList (fun a h=>axes a (sub (Finset.mem_toList.mp h))) di dq S.nodup_toList ok
      (fun p hp u hu heavy inside=>free _ hp _ hu heavy (Finset.mem_toList.mpr (sub (Finset.mem_toList.mp inside))))
      inI inQ (by rw [Finset.length_toList];have:=Finset.card_le_card sub;omega) small cut
      (by rw [Finset.toList_toFinset];exact fun a h=>clean a (sub h))
    dsimp only at law'
    rw [product_of_list,Finset.length_toList,Finset.toList_toFinset] at law'
    exact law'
  have phys:=vacancy_expansion E I Q A
  have ref:=inclusion_exclusion A (fun a=>∑g∈physicalBase n host a,w a g)
  rw [phys,ref,Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hs
  change |(n:ℝ)^t*((-1:ℝ)^S.card*(actual S:ℝ))-(L:ℝ)*((-1:ℝ)^S.card*_)|≤_
  have castsum : ((∏a∈S,∑g∈physicalBase n host a,w a g:ℚ):ℝ)=∏a∈S,∑g∈physicalBase n host a,(w a g:ℝ) := by push_cast;rfl
  rw [←castsum]
  rw [show (n:ℝ)^t*((-1:ℝ)^S.card*(actual S:ℝ))-(L:ℝ)*((-1:ℝ)^S.card*((∏a∈S,∑g∈physicalBase n host a,w a g:ℚ):ℝ))=
      (-1:ℝ)^S.card*((n:ℝ)^t*(actual S:ℝ)-(model S:ℝ)) by dsimp only [model];push_cast;ring,abs_mul]
  simpa using term S hs

end
end NoFourCircle.HostProbe
