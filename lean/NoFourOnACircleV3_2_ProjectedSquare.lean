import NoFourOnACircleV3_2_ProjectionFiber

/-! # The special-axis loss for the literal two-colour square construction -/
namespace NoFourCircle.SpecialProjection
open RootTestVariance CyclicProjection SpecialRanks RootTestGeometry JointPattern.Grid PaperPattern.Rejection
open AxisAssignments AxisAssignments.AllLine ThirdLayer ThirdLayer.SquareReference TwoColourPopulation
open ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer FirstSource FirstDirections FirstLineGraph PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private def base (e : Key) (s : ℤ) : ℤ×ℤ := if e=.column then (0,s) else (s,0)
private def slide (e : Key) (s : ℤ) : ℤ×ℤ :=match e with | .column=>(1,s) | .row=>(s,1) | .rising=>(s+1,-1) | .falling=>(s+1,1)

theorem axis_identity (e v : Key) (s t : ℤ) : Pools.axis (dir e) s=Pools.axis (dir v) t ↔ e=v ∧ s=t := by
  constructor
  · intro eq
    have one : Pools.axis (dir v) t (base e s):=eq ▸(show Pools.axis (dir e) s (base e s) by cases e <;> simp [base,dir,Pools.axis])
    have two : Pools.axis (dir v) t (slide e s):=eq ▸(show Pools.axis (dir e) s (slide e s) by cases e <;> simp [slide,dir,Pools.axis])
    cases e <;> cases v <;> simp [dir,Pools.axis,base,slide] at one two ⊢ <;> omega
  · rintro ⟨rfl,rfl⟩;rfl

def squareAxis (n : ℕ) (e : Key) (s : ℕ):=Pools.axis (dir e) (label n e s)
private def directions : List Key:=[.row,.column,.rising,.falling]

theorem projected_block {c n} (E : Construction c n) (e : Key) (s : ℕ) :
    projected E (squareAxis n e s)=(∑p∈grid n,((lineSites n (dir e) (point p)).map (fun q=>
       if Pools.polar (dir e) (point p) q=label n e s then partnerDensity E (dir e) (point p) q else 0)).sum)/(n:ℚ)^2 := by
  let B (v : Key) := ∑p∈grid n, ((lineSites n (dir v) (point p)).map (fun q=>if Pools.polar (dir v) (point p) q=label n e s then partnerDensity E (dir v) (point p) q else 0)).sum
  let W (v : Key) := ∑p∈grid n, ((lineSites n (dir v) (point p)).map (fun q=>if Pools.axis (dir v) (Pools.polar (dir v) (point p) q)=squareAxis n e s then partnerDensity E (dir v) (point p) q else 0)).sum
  have cut (v : Key) : W v=if v=e then B v else 0 := by
    unfold W B squareAxis;simp only [axis_identity];by_cases h:v=e <;> simp [h]
  change ((directions.map W).sum/(n:ℚ)^2)=B e/(n:ℚ)^2
  unfold directions;simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cut]
  cases e <;> simp

theorem projected_le {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1) (e : Key) (s : ℕ) :
    projected E (squareAxis n e s) ≤CyclicProjection.U n s (diag e) E.α E.β E.H := by
  let d:=dir e
  let V:=(grid n).sigma (fun p=>(lineSites n d (point p)).toFinset)
  let I (v:Σ _p:ThirdLayer.Site,GridPoint):=Pools.polar d (point v.1) v.2=label n e s
  let W:=V.filter I
  let f (v:Σ _p:ThirdLayer.Site,GridPoint):RootPair:=(point v.1,v.2)
  let Y:=W.image f
  let den (z:RootPair):=partnerDensity E d z.1 z.2
  have inj : Function.Injective f:=by intro x y eq;cases x;cases y;have p:=point_inj (congrArg Prod.fst eq);have q:=congrArg Prod.snd eq;congr
  have wk {v} (h:v∈W) :=Finset.mem_sigma.mp (Finset.mem_filter.mp h).1
  have raw:=fiber_bound E α β e s false Y (fun z hz=>by
    obtain ⟨v,h,rfl⟩:=Finset.mem_image.mp hz
    exact ⟨grid_point (wk h).1,List.mem_toFinset.mp (wk h).2,(Finset.mem_filter.mp h).2,Or.inl rfl⟩)
  change (∑z∈Y,den z)≤_ at raw
  have ident : (∑z∈Y,den z)=∑p∈grid n,((lineSites n d (point p)).map (fun q=>if Pools.polar d (point p) q=label n e s then partnerDensity E d (point p) q else 0)).sum := by
    rw [Finset.sum_image (fun _ _ _ _ eq=>inj eq),Finset.sum_filter,Finset.sum_sigma]
    apply Finset.sum_congr rfl;intro p _;exact List.sum_toFinset _ ((gridRows_nodup n 0 n).sublist List.filter_sublist)
  rw [ident] at raw
  rw [projected_block];exact div_le_div_of_nonneg_right raw (sq_nonneg _)

theorem key_index {c n} (E : Construction c n) (e : Key) : ∃i : SecondGraph.Dir (R n),point (direction (R n) i)=dir e := by
  obtain ⟨v,hv,h⟩:=List.mem_map.mp (dirs_special E.window.positiveR e)
  exact ⟨⟨_,List.idxOf_lt_length_of_mem hv⟩,by simpa [direction,List.get_eq_getElem] using h⟩

theorem occupied_le {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1) (e : Key) (s : ℕ) :
    (model E).occupancy (squareAxis n e s)≤E.α*E.β*CyclicProjection.tau n s (diag e) E.H := by
  obtain ⟨i,ei⟩:=key_index E e
  let d:=dir e
  let t:=label n e s
  have ax:squareAxis n e s=commonAxis i t:=by unfold squareAxis commonAxis;rw [ei]
  rw [ax,model_occupancy,ei];apply mul_le_mul_of_nonneg_left _ (mul_nonneg α.1 β.1)
  let Y:=(pairs n d t).toFinset
  have eq:=fiber_bound E α β e s true Y (fun z hz=>by
    have h:=ReflectionCount.pair_mem (List.mem_toFinset.mp hz)
    have g:parallel d z.1 z.2:=by have gg:=h.2.2.2.1;unfold parallel at gg ⊢;linarith only [gg]
    exact ⟨h.1,List.mem_filter.mpr ⟨h.2.1,decide_eq_true g⟩,h.2.2.2.2,Or.inr h.2.2.1.symm⟩)
  have special : d∈SecondGraph.four:=by apply List.mem_map.mpr;exact ⟨e,by cases e <;> decide,rfl⟩
  have own (z:RootPair):SecondAxisClipping.own n E.H d z=gridKernel n E.H z.1 d z.2:=if_pos special
  simp only [if_true] at eq
  rw [List.sum_toFinset _ (ReflectionCount.nodup n d t)] at eq
  unfold MomentVacancy.density;change (sumF (pairs n d t) (SecondAxisClipping.own n E.H d)/(n:ℚ)^2)≤_
  simp_rw [show SecondAxisClipping.own n E.H d=(fun z=>gridKernel n E.H z.1 d z.2) from funext own]
  exact div_le_div_of_nonneg_right eq (sq_nonneg _)

def excess {c n} (E : Construction c n) (e : Key) :=
  ((List.range (2*n-1)).map (fun s=>let a:=squareAxis n e s;max (projected E a+2*(model E).occupancy a-2) 0)).sum

theorem square_projection_loss {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1) :
    (excess E .row+excess E .column+excess E .rising+excess E .falling)/(2*(n:ℚ))≤43/(12*E.H)+28*E.H/(n:ℚ) := by
  have each (e : Key) : excess E e≤normalizedDirection n (diag e) E.α E.β E.H := by
    unfold excess normalizedDirection
    rw [←List.sum_toFinset _ List.nodup_range,←List.sum_toFinset _ List.nodup_range]
    apply Finset.sum_le_sum;intro s _;apply max_le_max_right 0
    have p:=projected_le E α β e s;have o:=occupied_le E α β e s;linarith only [p,o]
  have p:= (projection_lemma E.positive α β E.width.le).2
  apply le_trans _ p;apply div_le_div_of_nonneg_right _ (by positivity)
  have r:=each .row;have c:=each .column;have f:=each .falling;have u:=each .rising;dsimp only [diag] at r c f u;linarith only [r,c,f,u]

end
end NoFourCircle.SpecialProjection
