import NoFourOnACircleV3_2_IndependentLeafGates
import NoFourOnACircleV3_2_MomentDiscrepancies
import NoFourOnACircleV3_2_OrdinaryCancellation

/-! # Positivity of every reference policy and of the two deterministic loads -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

theorem total_nonnegative {α : Type} (xs : List α) (f : α→ℚ) (h : ∀u∈xs,0≤f u) :
    0≤FractionalClipping.total xs f:=List.sum_nonneg (fun z hz=>by obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz;exact h a ha)

theorem reference_response_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (d p : Site) (F : LineRecords.Record Site) (tag : Option Bool) :
    0≤(model E).response d p F true tag:=by
  let m:=model E
  rw [response_factors]
  apply mul_nonneg (square_response E w.first w.second ..).1
  have positive (L : List Axis) : 0≤(L.map (fun a=>1-m.occupancy a)).prod:=by
    induction L with
    | nil=>simp
    | cons a L ih=>exact mul_nonneg (sub_nonneg.mpr (w.trial a).2) ih
  apply positive

private theorem kernel_nonnegative {c n} (E : Construction c n) (d u v : Site) : 0≤(model E).K d u v:=by
  unfold Model.K;split
  · exact (AxisAssignments.AllLine.grid_kernel_bounds n E.width (point u) (point d) (point v)).1
  · exact zero_le_one

private theorem average_nonnegative {α : Type} (ys : List α) (g : α→ℚ) (h : ∀u,0≤g u) : 0≤LineRecords.average ys g:=
  div_nonneg (total_nonnegative ys g (fun u _=>h u)) (Nat.cast_nonneg _)

private theorem mark_probability (a l : ℚ) (A : 0≤a ∧ a≤1) (L : 0≤l ∧ l≤1) : 0≤a*l ∧ 0≤1-a*l:=
  ⟨mul_nonneg A.1 L.1,sub_nonneg.mpr ((mul_le_mul A.2 L.2 L.1 zero_le_one).trans_eq (one_mul _))⟩

theorem reference_partner_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (d p : Site) (hd : d∈(model E).dirs) (tag : Bool) (u : Site) :
    0≤(model E).partnerResponse d p tag u:=by
  have rate:=mark_probability (if tag then E.α else E.β) _ (by split;exact w.first;exact w.second) (lambda_range E d p hd)
  exact add_nonneg (mul_nonneg rate.2 (reference_response_nonnegative E w ..)) (mul_nonneg rate.1 (average_nonnegative _ _ (fun v=>mul_nonneg (kernel_nonnegative E d u v) (reference_response_nonnegative E w ..))))

theorem reference_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (p : Site) (pg : p∈grid n) (r : Policy) :
    0≤(model E).reference p r:=by
  let m:=model E
  have free d (hd : d∈m.dirs) : 0≤m.freeResponse d p:=by
    have first:=mark_probability E.α _ w.first (lambda_range E d p hd)
    have second:=mark_probability E.β _ w.second (lambda_range E d p hd)
    unfold Model.freeResponse LineRecords.expectation
    apply add_nonneg (add_nonneg (add_nonneg _ _) _) _
    · exact mul_nonneg (mul_nonneg first.2 second.2) (reference_response_nonnegative E w ..)
    · exact mul_nonneg (mul_nonneg first.1 second.2) (average_nonnegative _ _ (fun _=>reference_response_nonnegative E w ..))
    · exact mul_nonneg (mul_nonneg second.1 first.2) (average_nonnegative _ _ (fun _=>reference_response_nonnegative E w ..))
    · exact mul_nonneg (mul_nonneg first.1 second.1) (average_nonnegative _ _ (fun u=>average_nonnegative _ _ (fun v=>mul_nonneg (kernel_nonnegative E d u v) (reference_response_nonnegative E w ..))))
  let f (d : Site):=match r with
    | .free=>m.freeResponse d p
    | .fixed d' F=>if d=d' then m.response d p F true none else m.freeResponse d p
    | .partner d' tag u=>if d=d' then m.partnerResponse d p tag u else m.freeResponse d p
  have nn d (hd : d∈m.dirs) : 0≤f d:=by
    cases r with
    | free=>exact free d hd
    | fixed a F=>dsimp only [f];split;exact reference_response_nonnegative E w ..;exact free d hd
    | partner a tag u=>dsimp only [f];split;exact reference_partner_nonnegative E w d p hd tag u;exact free d hd
  have prod (ds : List Direction) (includeAll : ∀d∈ds,d∈m.dirs) : 0≤Nibble.product (ds.map f):=by
    induction ds with
    | nil=>exact zero_le_one
    | cons d ds ih=>exact mul_nonneg (nn d (includeAll _ List.mem_cons_self)) (ih (fun e h=>includeAll _ (List.mem_cons_of_mem _ h)))
  have v:=div_nonneg (prod _ (fun _ h=>h)) (mul_nonneg (by norm_num : (0:ℚ)≤2) (square_G_pos E w.first w.second p pg).le)
  cases r <;> exact v

theorem line_load_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (d p : Site) (F : LineRecords.Record Site) :
    0≤(model E).lineReference d p F:=
  div_nonneg (total_nonnegative _ _ (fun u hu=>reference_nonnegative E w u (Finset.mem_toList.mp (List.mem_filter.mp hu).1) _)) (Nat.cast_nonneg _)

theorem axis_load_nonnegative {c n} (E : Construction c n) (w : MomentPaperWindow E) (d : Direction) (a : Axis) :
    0≤(model E).axisReference d a:=by
  apply div_nonneg _ (sq_nonneg _)
  apply total_nonnegative
  intro p hp;apply total_nonnegative
  intro u _;split
  · exact add_nonneg (mul_nonneg w.first.1 (reference_nonnegative E w p (Finset.mem_toList.mp hp) _))
      (mul_nonneg w.second.1 (reference_nonnegative E w p (Finset.mem_toList.mp hp) _))
  · exact le_rfl

end
end NoFourCircle.ThirdLayer.MergedRootLines
