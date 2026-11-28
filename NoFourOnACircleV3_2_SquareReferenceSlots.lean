import NoFourOnACircleV3_2_SquareCosts
/-! # Actual masses of the two ordinary slots in the square reference experiment -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections RootTestGeometry RootTestVariance
open PaperScale PopulationTransfer SecondGraph JointPattern.Grid AxisAssignments
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem outside_four (d : Direction) (ordinary : special d=false) : point d∉SecondGraph.four := by
  intro hit
  obtain ⟨e,_,id⟩:=List.mem_map.mp hit
  have eq : (fun g : GridPoint=> (g.x,g.y)) (dir e)=d := congrArg (fun g : GridPoint=>(g.x,g.y)) id
  rw [←eq] at ordinary
  have h : special ((dir e).x,(dir e).y)=true := by cases e <;> rfl
  rw [h] at ordinary
  contradiction

theorem ordinary_occupancy_exact {c n} (E : Construction c n) (d p u : ThirdLayer.Site) (hd : d∈inventory (R n))
    (sp : special d=false) (hp : p∈grid n) (hu : u∈grid n) (ne : p≠u) (on : aligned d p u=true) :
    (model E).occupancy (ProbeGraph.axisOf p u)=E.α*E.β*(model E).pairDensity (ProbeGraph.axisOf p u) := by
  obtain ⟨i,s,rfl,ax⟩:=axis_along d p u hd hp hu ne on
  let d:=point (direction (R n) i)
  have no : d∉SecondGraph.four:=outside_four _ sp
  have total (xs : List RootPair) : sumF xs (SecondAxisClipping.own n E.H d)=(xs.length:ℚ) := by
    induction xs with
    | nil => simp [sumF]
    | cons v xs ih => simp only [sumF,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
                      rw [ih,SecondAxisClipping.own,if_neg no,add_comm]
  rw [ax,model_occupancy,pair_density_exact,MomentVacancy.density,total]

def referenceSlot {c n} (E : Construction c n) (t : Test) :=
  (if t.label then E.β else E.α)*(E.α*E.β)*ordinaryDensity (model E) t.dir t.root

theorem ordinary_slot_integral {c n} (E : Construction c n) (p d : ThirdLayer.Site) (hp : p∈grid n) (hd : d∈inventory (R n))
    (sp : special d=false) (t : ℚ) :
    let m:=model E;1-t*m.lambda d p+t*m.lambda d p*LineRecords.average (m.line d p) (m.markSurvival p)=
      1-t*(E.α*E.β)*ordinaryDensity m d p := by
  let m:=model E
  let L:=m.line d p
  let g (u : ThirdLayer.Site):=m.pairDensity (ProbeGraph.axisOf p u)
  have on (u) (hu : u∈L) : u∈grid n ∧ aligned d p u=true := by
    obtain ⟨inside,along⟩:=List.mem_filter.mp hu
    exact ⟨Finset.mem_toList.mp inside,along⟩
  have mass (xs : List ThirdLayer.Site) (sub : ∀u∈xs,u∈L) :
      FractionalClipping.total xs (m.markSurvival p)=(xs.length:ℚ)-E.α*E.β*FractionalClipping.total (xs.filter (fun u=>decide (u≠p))) g := by
    induction xs with
    | nil => simp [FractionalClipping.total]
    | cons u xs ih =>
      have previous:=ih (fun x hx=>sub x (List.mem_cons_of_mem u hx))
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at previous ⊢
      rw [previous]
      have geo:=on u (sub u List.mem_cons_self)
      by_cases hit : p=u
      · subst u;simp [Model.markSurvival];ring
      · have occ:=ordinary_occupancy_exact E d p u hd sp hp geo.1 hit geo.2
        change m.occupancy (ProbeGraph.axisOf p u)=E.α*E.β*g u at occ
        simp [Model.markSurvival,hit,Ne.symm hit,occ];ring
  have pn : p∈L := List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp,by simp [aligned]⟩
  have len : (L.length:ℚ)≠0 := by exact_mod_cast (List.length_pos_of_mem pn).ne'
  have norm : (n:ℚ)≠0 :=by exact_mod_cast (show 0<n from E.positive).ne'
  change 1-t*m.lambda d p+t*m.lambda d p*LineRecords.average L (m.markSurvival p)=1-t*(E.α*E.β)*ordinaryDensity m d p
  unfold LineRecords.average Model.lambda ordinaryDensity
  rw [mass L (fun _ h=>h)]
  change 1-t*((L.length:ℚ)/n)+t*((L.length:ℚ)/n)*(((L.length:ℚ)-E.α*E.β*FractionalClipping.total (L.filter _) g)/L.length)=
    1-t*(E.α*E.β)*(FractionalClipping.total (L.filter _) g/n)
  field_simp
  ring

/-- Integrating both labelled marks on an ordinary line gives two
independent failure masses, with the actual line length and vacancy table. -/
theorem ordinary_response_exact {c n} (E : Construction c n) (p d : ThirdLayer.Site) (hp : p∈grid n) (hd : d∈inventory (R n))
    (sp : special d=false) :
    (model E).freeResponse d p=(1-referenceSlot E ⟨p,d,false⟩)*(1-referenceSlot E ⟨p,d,true⟩) := by
  let m:=model E
  let L:=m.line d p
  have block:=ordinary_slot_integral E p d hp hd sp
  rw [Model.ordinary_reference _ _ _ sp]
  change (_-E.α*m.lambda d p+E.α*m.lambda d p*LineRecords.average L (m.markSurvival p))*
    (_-E.β*m.lambda d p+E.β*m.lambda d p*LineRecords.average L (m.markSurvival p))=_
  rw [block,block];rfl

theorem slot_bounds {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (d : Direction) (hd : d∈inventory (R n)) (hs : special d=false) (label : Bool) :
    0≤referenceSlot E ⟨p,d,label⟩ ∧ referenceSlot E ⟨p,d,label⟩≤ordinaryDensity (model E) d p := by
  have den:=(local_ordinary E p d hp hd hs).1
  have ab : 0≤E.α*E.β ∧ E.α*E.β≤1:= ⟨mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul 1)⟩
  have h (x : ℚ) (lo : 0≤x) (hi : x≤1) :
      0≤x*(E.α*E.β)*ordinaryDensity (model E) d p ∧ x*(E.α*E.β)*ordinaryDensity (model E) d p≤ordinaryDensity (model E) d p :=
    ⟨mul_nonneg (mul_nonneg lo ab.1) den,mul_le_of_le_one_left den ((mul_le_mul hi ab.2 ab.1 zero_le_one).trans_eq (one_mul 1))⟩
  cases label
  · exact h _ a.1 a.2
  · exact h _ b.1 b.2

theorem slot_sum {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (z : Direction) :
    ((remainingSlots p (keepForced z) (model E).dirs).map (referenceSlot E)).sum≤128 := by
  let m:=model E
  let g:=fun d=>ordinaryDensity m d p
  have bound (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      ((remainingSlots p (keepForced z) ds).map (referenceSlot E)).sum≤2*((ds.filter (fun d=> !special d)).map g).sum := by
    induction ds with
    | nil => simp [remainingSlots]
    | cons d ds ih =>
      have tail:=ih (fun x hx=>sub x (List.mem_cons_of_mem d hx))
      cases k : keepForced z d with
      | false =>
        have hs:=keepForced_full z d k
        have l:=(slot_bounds E a b p hp d (sub _ List.mem_cons_self) hs false).2
        have r:=(slot_bounds E a b p hp d (sub _ List.mem_cons_self) hs true).2
        simp only [remainingSlots,List.flatMap_cons,k,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,
          List.filter_cons,hs,Bool.not_false,ite_true] at tail ⊢
        dsimp only [g,m] at tail ⊢
        linarith only [l,r,tail]
      | true =>
        simp only [remainingSlots,List.flatMap_cons,k,ite_true,List.nil_append] at tail ⊢
        cases hs:special d with
        | true => simpa [hs] using tail
        | false =>
          have den:=(local_ordinary E p d hp (sub _ List.mem_cons_self) hs).1
          simp only [List.filter_cons,hs,Bool.not_false,ite_true,List.map_cons,List.sum_cons]
          dsimp only [g,m] at tail ⊢
          linarith only [tail,den]
  have h:=bound m.dirs (fun _ hd=>hd)
  have total:=ordinary_sum E p hp
  change _≤2*(((m.dirs.filter (fun d=> !special d)).map g).sum) at h
  change (((m.dirs.filter (fun d=> !special d)).map g).sum)≤64 at total
  linarith only [h,total]

private theorem remaining_table {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (d : Direction) (t : Test)
    (ht : t∈remainingSlots p (keepForced d) (model E).dirs) : 0≤referenceSlot E t := by
  obtain ⟨e,he,k⟩:=List.mem_flatMap.mp ht
  cases f : keepForced d e with
  | true => simp [f] at k
  | false =>
    simp only [f,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact (slot_bounds E a b p hp e he (keepForced_full d e f) _).1

/-- The independent reference expansion of all unretained ordinary slots
of two actual square roots has kth unsigned coefficient at most 256ᵏ/k!.
The constant includes both labels and both roots. -/
theorem square_ordinary_factorial {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (p q : ThirdLayer.Site) (hp : p∈grid n) (hq : q∈grid n) (d e : Direction) (k : ℕ) :
    let J:=remainingSlots p (keepForced d) (model E).dirs++remainingSlots q (keepForced e) (model E).dirs
    (Bonferroni.factorial k:ℚ)*Bonferroni.elementary (J.map (referenceSlot E)) k≤(256:ℚ)^k := by
  intro J
  have nn : ∀x∈J.map (referenceSlot E),0≤x := by
    intro x hx;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
    exact (List.mem_append.mp ht).elim (remaining_table E a b p hp d t) (remaining_table E a b q hq e t)
  have tot : (J.map (referenceSlot E)).sum≤256 := by
    simp only [J,List.map_append,List.sum_append]
    linarith only [slot_sum E a b p hp d,slot_sum E a b q hq e]
  exact (Bonferroni.elementary_factorial_bound _ nn k).trans (pow_le_pow_left₀ (List.sum_nonneg nn) tot k)

end
end NoFourCircle.ThirdLayer.SquareReference
