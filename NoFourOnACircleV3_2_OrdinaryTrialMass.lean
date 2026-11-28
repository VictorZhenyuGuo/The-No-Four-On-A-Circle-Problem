import NoFourOnACircleV3_2_TablePartnerMass

/-! # Exact positive ordinary tests on an independent complete two-label line -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def marginal {L : Type*} [Fintype L] (n : ℕ) (α : ℚ) : Option L→ℚ
  | none=>1-(α/n)*(Fintype.card L)
  | some _=>α/n

def markHit {n} (m : Model) (d p : Site) : Option (line n (point d) (point p))→ℚ
  | none=>0
  | some u=>if loc u.val=p then 0 else m.occupancy (ProbeGraph.axisOf p (loc u.val))

theorem ordinary_factorizes {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (ordinary : special (direction (R n) i)=false)
    (x y : Option (line n (point (direction (R n) i)) (point p))) :
    independent (atLine (direction (R n) i) p x y) E.α E.β E.H=marginal n E.α x*marginal n E.β y := by
  have kernel (u v : line n (point (direction (R n) i)) (point p)) : K n E.H (point (direction (R n) i)) u v=1:=by
    rw [←ref_kernel E i p u v,Model.K,if_neg (by simp [ordinary])]
  cases x <;> cases y <;> simp [atLine,independent,FrozenLine.density,marginal,size,kernel] <;> ring

theorem single_slot {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (pg : p∈grid n)
    (ordinary : special (direction (R n) i)=false) (tag req : Bool) :
    let d:=direction (R n) i
    let m:=model E
    let t:=if tag then E.β else E.α
    (∑x : Option (line n (point d) (point p)),marginal n t x*(if req then markHit m d p x else 1))=
      if req then referenceSlot E ⟨p,d,tag⟩ else 1 := by
  intro d m t
  cases req with
  | false=>simp [Fintype.sum_option,marginal];ring
  | true=>
    let L:=line n (point d) (point p)
    let g (w : Site):=m.pairDensity (ProbeGraph.axisOf p w)
    have one (v : L) : (if loc v.val=p then 0 else m.occupancy (ProbeGraph.axisOf p (loc v.val)))=
        E.α*E.β*(if loc v.val=p then 0 else g (loc v.val)) := by
      by_cases eq : loc v.val=p
      · simp [eq]
      · have hit:=line_site_image E d p ▸Finset.mem_image_of_mem loc v.prop
        have geo:=List.mem_filter.mp (List.mem_toFinset.mp (show loc v.val∈(m.line d p).toFinset from hit))
        rw [if_neg eq,if_neg eq,ordinary_occupancy_exact E d p _ (List.get_mem ..) ordinary pg (Finset.mem_toList.mp geo.1) (Ne.symm eq) geo.2]
    have trimmed (xs : List Site) : FractionalClipping.total xs (fun v=>if v=p then 0 else g v)=
        FractionalClipping.total (xs.filter (fun v=>decide (v≠p))) g := by
      induction xs with
      | nil=>rfl
      | cons v xs ih=>by_cases eq:v=p <;> simp [FractionalClipping.total,eq] at ih ⊢ <;> exact ih
    have sum:=total_line_sum E d p (fun v=>if v=p then 0 else g v)
    rw [trimmed] at sum
    rw [Fintype.sum_option]
    simp only [marginal,markHit,ite_true,mul_zero,zero_add,one,mul_assoc,←Finset.mul_sum]
    rw [←sum]
    change t / ↑n * (E.α * (E.β * _))=t*(E.α*E.β)*(_/n)
    ring

/-- A direction can be selected with neither, one, or both labels.
The true marginal failure masses factor for all four choices, including
when the complete reference allows both tags at the very same site. -/
theorem ordinary_trials {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (pg : p∈grid n)
    (ordinary : special (direction (R n) i)=false) (left right : Bool) :
    let d:=direction (R n) i
    let m:=model E
    let L:=line n (point d) (point p)
    (∑x : Option L,∑y : Option L,independent (atLine d p x y) E.α E.β E.H*
      ((if left then markHit m d p x else 1)*(if right then markHit m d p y else 1)))=
      (if left then referenceSlot E ⟨p,d,false⟩ else 1)*(if right then referenceSlot E ⟨p,d,true⟩ else 1) := by
  intro d m L
  have first:=single_slot E i p pg ordinary false left
  have second:=single_slot E i p pg ordinary true right
  rw [←first,←second]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;rw [ordinary_factorizes E i p ordinary x y];simp only [Bool.false_eq_true,ite_false,ite_true];dsimp only [d,m];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
