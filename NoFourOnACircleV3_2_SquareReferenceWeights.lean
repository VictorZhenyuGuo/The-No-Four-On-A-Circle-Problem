import NoFourOnACircleV3_2_SquareReferenceSlots
/-! # Uniform weight bounds for the three one-root reference experiments -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections RootTestGeometry RootTestVariance
open RowConditional PaperScale PopulationTransfer SecondGraph JointPattern.Grid AxisAssignments
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem reference_trial_contract (m : Model) (gate : ∀a,|1-m.occupancy a|≤1)
    (d p : ThirdLayer.Site) (r : LineRecords.Record ThirdLayer.Site) (forced : Option Bool) :
    |m.response d p r true forced|≤|m.response d p r false none| := by
  let C (u : Bool×ThirdLayer.Site):=if special d then m.compensate (ProbeGraph.axisOf p u.2) else 1
  let g (u : Bool×ThirdLayer.Site):=if some u.1≠forced then 1-m.occupancy (ProbeGraph.axisOf p u.2) else 1
  have cap (u) : |g u|≤1 := by unfold g;split;exact gate _;simp
  have prod (xs : List (Bool×ThirdLayer.Site)) :
      |Nibble.product (xs.map (fun u=>C u*g u))|≤|Nibble.product (xs.map C)| := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      simp only [List.map_cons,Nibble.product,abs_mul]
      apply mul_le_mul _ ih (abs_nonneg _) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (cap u) (abs_nonneg _)).trans_eq (mul_one _)
  unfold Model.response
  rw [abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,mul_one,decide_eq_true_eq,C,g] using
    prod _

private theorem average_cap {X : Type} (xs : List X) (f : X→ℚ) (C : ℚ) (nn : 0≤C) (ok : ∀u∈xs,|f u|≤C) :
    |LineRecords.average xs f|≤C := by
  have mass (ys : List X) (inc : ∀u∈ys,u∈xs) : |FractionalClipping.total ys f|≤(ys.length:ℚ)*C := by
    induction ys with
    | nil => simp [FractionalClipping.total]
    | cons u ys ih =>
      have tail:=ih (fun v hv=>inc v (List.mem_cons_of_mem u hv))
      have head:=ok u (inc _ List.mem_cons_self)
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le ..).trans ((add_le_add head tail).trans_eq (by ring))
  by_cases zero : xs=[]
  · simp [zero,LineRecords.average,nn]
  · have pos : (0:ℚ)<xs.length:=by exact_mod_cast List.length_pos_iff.mpr zero
    unfold LineRecords.average
    rw [abs_div,abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr ((mass xs (fun _ h=>h)).trans_eq (mul_comm _ _))

private theorem mix (p x y C : ℚ) (prob : 0≤p ∧ p≤1) (hx : |x|≤C) (hy : |y|≤C) :
    |(1-p)*x+p*y|≤C := by
  have t:=abs_add_le ((1-p)*x) (p*y)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr prob.2),abs_of_nonneg prob.1] at t
  exact t.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr prob.2))
    (mul_le_mul_of_nonneg_left hy prob.1)).trans_eq (by ring))

private theorem exper_cap {X : Type} (xs : List X) (p q H B : ℚ) (K : X→X→ℚ) (f : LineRecords.Record X→ℚ)
    (p0 : 0≤p ∧ p≤1) (q0 : 0≤q ∧ q≤1) (h : 1≤H) (b : 0≤B)
    (kk : ∀u v,|K u v|≤H) (ff : ∀r,|f r|≤B) : |LineRecords.expectation xs p q K f|≤H*B := by
  let avg:=LineRecords.average xs
  have cap:=le_mul_of_one_le_left b h
  let t:=H*B
  have nn : 0≤t:=mul_nonneg (zero_le_one.trans h) b
  have single (x : X→LineRecords.Record X) : |avg (fun u=>f (x u))|≤t := average_cap _ _ _ nn (fun u _=>(ff _).trans cap)
  have pair : |avg (fun u=>avg (fun v=>K u v*f (.both u v)))|≤t := by
    apply average_cap _ _ _ nn;intro u _
    apply average_cap _ _ _ nn;intro v _
    rw [abs_mul];exact mul_le_mul (kk ..) (ff _) (abs_nonneg _) (zero_le_one.trans h)
  have out:=mix p _ _ t p0 (mix q _ _ t q0 ((ff .empty).trans cap) (single .second)) (mix q _ _ t q0 (single .first) pair)
  apply le_trans (le_of_eq (congrArg abs ?_)) out
  unfold LineRecords.expectation
  dsimp only [avg];ring

theorem lambda_range {c n} (E : Construction c n) (d p : ThirdLayer.Site) (hd : d∈(model E).dirs) :
    0≤(model E).lambda d p ∧ (model E).lambda d p≤1 := by
  have nz : d≠(0,0) := by
    have fw:=(Finset.mem_filter.mp (Finset.mem_toList.mp (show d∈inventory (R n) from hd))).2.1
    rintro rfl;simp [FirstDirections.forward] at fw
  have xs:=((grid n).nodup_toList.filter (aligned d p))
  have eq : ((grid n).toList.filter (aligned d p)).toFinset=(grid n).filter (fun x=>aligned d p x) := by ext; simp
  have nl : ((model E).line d p).length≤n := by
    change ((grid n).toList.filter (aligned d p)).length≤n
    rw [←List.toFinset_card_of_nodup xs,eq];exact line_card n d nz p
  have np : (0:ℚ)<n :=by exact_mod_cast E.positive
  exact ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr (by exact_mod_cast nl)⟩

private theorem tagged_prob (x y : ℚ) (a : 0≤x ∧ x≤1) (b : 0≤y ∧ y≤1) :
    0≤x*y ∧ x*y≤1 := ⟨mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul 1)⟩

def referenceCap (H : ℚ) := (2:ℚ)^512*(9*H^2)^5

def policyFactor (m : Model) (p : ThirdLayer.Site) (policy : Policy) (d : Direction) : ℚ :=
  match policy with
  | .free => m.freeResponse d p
  | .fixed b F => if d=b then m.response d p F true none else m.freeResponse d p
  | .partner b i u => if d=b then m.partnerResponse d p i u else m.freeResponse d p

def filteredReference (m : Model) (p : ThirdLayer.Site) (policy : Policy) (ds : List Direction) : ℚ :=
  Nibble.product (ds.map (policyFactor m p policy))/(2*m.G p)

theorem filtered_reference_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (p : ThirdLayer.Site) (hp : p∈grid n) (policy : Policy)
    (ds : List Direction) (sub : ds.Sublist (model E).dirs) :
    |filteredReference (model E) p policy ds|≤referenceCap E.H := by
  let m:=model E
  let z : Direction:=match policy with | .free => (0,0) | .fixed d _ | .partner d _ _ => d
  let f (d : Direction):=match policy with
    | .free=>m.freeResponse d p
    | .fixed d' F=>if d=d' then m.response d p F true none else m.freeResponse d p
    | .partner d' i u=>if d=d' then m.partnerResponse d p i u else m.freeResponse d p
  let C:=9*E.H^2
  have h1 : 1≤E.H:=by linarith only [E.width]
  have h0:=zero_le_one.trans h1
  have c1 : 1≤C:=by dsimp only [C];nlinarith only [one_le_pow₀ h1 (n:=2)]
  have b0 : 0≤9*E.H:=by linarith only [h0]
  have bC : 9*E.H≤C:=by dsimp only [C];nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have kk (d u v : ThirdLayer.Site) : |m.K d u v|≤E.H := by
    unfold Model.K
    split
    · have k:=AxisAssignments.AllLine.grid_kernel_bounds n E.width (point u) (point d) (point v)
      exact (abs_of_nonneg k.1).le.trans k.2
    · simpa only [abs_one] using h1
  have ff (d : Direction) (a : ThirdLayer.Site) (r : LineRecords.Record ThirdLayer.Site) (forced : Option Bool) :
      |m.response d a r true forced|≤9*E.H := (reference_trial_contract m gate d a r forced).trans ((square_response E α β d a r).2)
  have free (d) (hd : d∈m.dirs) : |m.freeResponse d p|≤C := by
    have l:=lambda_range E d p hd
    exact (exper_cap (m.line d p) _ _ _ _ (m.K d) _ (tagged_prob _ _ α l) (tagged_prob _ _ β l) h1 b0 (kk d) (fun r=>ff d p r none)).trans_eq (by dsimp [C]; ring)
  have part (d) (hd : d∈m.dirs) (i : Bool) (u : ThirdLayer.Site) : |m.partnerResponse d p i u|≤C := by
    have pr:=tagged_prob (if i then E.α else E.β) _ (by split;exact α;exact β) (lambda_range E d p hd)
    unfold Model.partnerResponse
    apply mix _ _ _ C pr ((ff ..).trans bC)
    apply average_cap _ _ C (zero_le_one.trans c1)
    intro v _
    rw [abs_mul]
    exact (mul_le_mul (kk d u v) (ff ..) (abs_nonneg _) h0).trans_eq (by dsimp only [C];ring)
  have weak (d) (hd : d∈m.dirs) : |f d|≤C := by
    cases policy with
    | free=>exact free d hd
    | fixed x F=>dsimp only [f];split;exact (ff ..).trans bC;exact free d hd
    | partner x i u=>dsimp only [f];split;exact part d hd i u;exact free d hd
  have tight (d) (hd : d∈m.dirs) (no : keepForced z d=false) : |f d|≤1 := by
    have sp:=keepForced_full z d no
    have ndz : d≠z:=by simpa [keepForced,sp] using no
    have same : f d=m.freeResponse d p:=by cases policy <;> simp_all [f,z]
    rw [same,ordinary_response_exact E p d hp hd sp,abs_mul]
    have g:=local_ordinary E p d hp hd sp
    have one (i : Bool) : |1-referenceSlot E ⟨p,d,i⟩|≤1:=by
      have b:=slot_bounds E α β p hp d hd sp i
      exact abs_le.mpr ⟨by linarith only [b.2,g.2.1],by linarith only [b.1]⟩
    exact (mul_le_mul (one false) (one true) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have prod (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      |Nibble.product (ds.map f)|≤C^(ds.filter (keepForced z)).length := by
    induction ds with
    | nil=>simp [Nibble.product]
    | cons d ds ih=>
      have tail:=ih (fun x hx=>sub x (List.mem_cons_of_mem d hx))
      have hd:=sub d List.mem_cons_self
      cases k : keepForced z d with
      | true=>simpa only [List.map_cons,Nibble.product,abs_mul,List.filter_cons,k,ite_true,List.length_cons,pow_succ'] using
          mul_le_mul (weak d hd) tail (abs_nonneg _) (zero_le_one.trans c1)
      | false=>simpa only [List.map_cons,Nibble.product,abs_mul,List.filter_cons,k,Bool.false_eq_true,ite_false,one_mul] using
          mul_le_mul (tight d hd k) tail (abs_nonneg _) zero_le_one
  have count := (sub.filter (keepForced z)).length_le.trans (kept_count (R n) z)
  have whole:=(prod ds (fun _ h=>sub.subset h)).trans (pow_le_pow_right₀ c1 count)
  change |Nibble.product (ds.map f)/(2*m.G p)|≤_
  rw [div_eq_mul_inv,abs_mul,mul_comm]
  exact mul_le_mul (square_denominator E α β p hp) whole (abs_nonneg _) (by positivity)

theorem square_reference_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (p : ThirdLayer.Site) (hp : p∈grid n) (policy : Policy) :
    |(model E).reference p policy|≤referenceCap E.H := by
  have h:=filtered_reference_cap E α β gate p hp policy (model E).dirs (List.Sublist.refl _)
  cases policy <;> exact h

theorem square_referenceWeight {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (d : Direction) (e : Chord) (hp : e.1∈grid n) :
    |referenceWeight (model E) d e|≤2*referenceCap E.H := by
  let m:=model E
  let V (l : Bool):=m.reference e.1 (.partner d l e.2)
  have cap (l): |V l|≤referenceCap E.H:=square_reference_cap E α β gate e.1 hp _
  change |E.α*V false+E.β*V true|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg α.1,abs_of_nonneg β.1,two_mul]
  exact add_le_add ((mul_le_mul α.2 (cap false) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    ((mul_le_mul β.2 (cap true) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- A single power of the paper bandwidth dominates the two labelled partner weights. -/
theorem referenceCap_power {H : ℚ} (h : 9≤H) : 2*referenceCap H≤H^528 := by
  have two : 2≤H:=by linarith only [h]
  have hp : 0≤H:=by linarith only [h]
  have inner : 9*H^2≤H^3 := (mul_le_mul_of_nonneg_right h (sq_nonneg H)).trans_eq (pow_succ' H 2).symm
  unfold referenceCap
  have bb := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) two 512)
    (pow_le_pow_left₀ (by positivity) inner 5) (by positivity) (pow_nonneg hp 512)
  apply (mul_le_mul two bb (by positivity) hp).trans_eq
  rw [←pow_mul,←pow_add,←pow_succ']

end
end NoFourCircle.ThirdLayer.SquareReference
