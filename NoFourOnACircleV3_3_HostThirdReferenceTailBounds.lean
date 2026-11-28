import NoFourOnACircleV3_3_HostThirdLoadCompensation
import NoFourOnACircleV3_2_ReferenceProduct

/-! # Reference products and omitted ordinary tails for actual hosts -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SpecialRanks HostKernel HostAxisMass PaperPattern.Rejection
open FixedOrder TwoColourPopulation RowConditional SecondGraph AxisAssignments
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem reference_product (D : Data) (w : LoadWindow D) (p : ThirdLayer.Site) (hp : p∈D.sites) (b : Direction) (r : Policy)
    (fit : fitsDirection b r) :
    let m:=D.model
    m.reference p r=retainedReference m p r b*Bonferroni.survive ((remainingSlots p (keepForced b) m.dirs).map (referenceSlot D)) := by
  intro m
  let f:=policyFactor m p r
  have ordinary (d) (hd : d∈m.dirs) (h : keepForced b d=false) :
      f d=(1-referenceSlot D ⟨p,d,false⟩)*(1-referenceSlot D ⟨p,d,true⟩) := by
    have s:=keepForced_full b d h
    have ne : d≠b:=by simpa [keepForced,s] using h
    have v : f d=m.freeResponse d p:=by cases r <;> simp_all [f,policyFactor,fitsDirection]
    rw [v];exact ordinary_response_exact D w.positive w.window.positiveR p d hp hd s
  have identity (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      Nibble.product (ds.map f)=Nibble.product ((ds.filter (keepForced b)).map f)*
        Bonferroni.survive ((remainingSlots p (keepForced b) ds).map (referenceSlot D)) := by
    induction ds with
    | nil=>simp [Nibble.product,Bonferroni.survive,remainingSlots]
    | cons d ds ih=>
      have tail:=ih (fun y hy=>sub y (List.mem_cons_of_mem d hy))
      cases t : keepForced b d with
      | true=>
        simp only [List.map_cons,Nibble.product,List.filter_cons,t,ite_true,remainingSlots,List.flatMap_cons,List.nil_append] at tail ⊢
        rw [tail];ring
      | false=>
        have one:=ordinary _ (sub _ List.mem_cons_self) t
        simp only [List.map_cons,Nibble.product,List.filter_cons,t,Bool.false_eq_true,ite_false,remainingSlots,List.flatMap_cons,List.cons_append,List.nil_append] at tail ⊢
        rw [tail,one]
        simp only [Bonferroni.survive,List.map_cons,List.prod_cons]
        ring
  have full : m.reference p r=Nibble.product (m.dirs.map f)/(2*m.G p):=by cases r <;> rfl
  rw [full,identity m.dirs (fun _ h=>h)]
  unfold retainedReference filteredReference
  dsimp only [f]
  ring

theorem valid_slot (D : Data) (w : LoadWindow D)
    (p : ThirdLayer.Site) (hp : p∈D.sites) (b : Direction) (t : Test)
    (ht : t∈remainingSlots p (keepForced b) (D.model).dirs) : 0≤referenceSlot D t ∧ referenceSlot D t≤1 := by
  obtain ⟨d,hd,k⟩:=List.mem_flatMap.mp ht
  cases f : keepForced b d with
  | true => simp [f] at k
  | false =>
    have sp:=keepForced_full b d f
    have bd (i : Bool) :=reference_slot_bounds D w p d hp hd sp i
    have zs:=local_ordinary D w.window w.positive p d hp hd sp
    have big : ordinaryDensity (D.model) d p≤1:=by linarith only [zs.2.1]
    simp only [f,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact ⟨(bd _).1,(bd _).2.trans big⟩

theorem slot_sum (D : Data) (w : LoadWindow D)
    (p : ThirdLayer.Site) (hp : p∈D.sites) (z : Direction) :
    ((remainingSlots p (keepForced z) (D.model).dirs).map (referenceSlot D)).sum≤128 := by
  let m:=D.model
  let g:=fun d=>ordinaryDensity m d p
  have bound (ds : List Direction) (sub : ∀d∈ds,d∈m.dirs) :
      ((remainingSlots p (keepForced z) ds).map (referenceSlot D)).sum≤2*((ds.filter (fun d=> !special d)).map g).sum := by
    induction ds with
    | nil => simp [remainingSlots]
    | cons d ds ih =>
      have tail:=ih (fun x hx=>sub x (List.mem_cons_of_mem d hx))
      cases k : keepForced z d with
      | false =>
        have hs:=keepForced_full z d k
        have l:=(reference_slot_bounds D w p d hp (sub _ List.mem_cons_self) hs false).2
        have r:=(reference_slot_bounds D w p d hp (sub _ List.mem_cons_self) hs true).2
        simp only [remainingSlots,List.flatMap_cons,k,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,
          List.filter_cons,hs,Bool.not_false,ite_true] at tail ⊢
        dsimp only [g,m] at tail ⊢
        linarith only [l,r,tail]
      | true =>
        simp only [remainingSlots,List.flatMap_cons,k,ite_true,List.nil_append] at tail ⊢
        cases hs:special d with
        | true => simpa [hs] using tail
        | false =>
          have den:=(local_ordinary D w.window w.positive p d hp (sub _ List.mem_cons_self) hs).1
          simp only [List.filter_cons,hs,Bool.not_false,ite_true,List.map_cons,List.sum_cons]
          dsimp only [g,m] at tail ⊢
          linarith only [tail,den]
  have h:=bound m.dirs (fun _ hd=>hd)
  have total:=ordinary_sum D w.window w.positive p hp
  change _≤2*(((m.dirs.filter (fun d=> !special d)).map g).sum) at h
  change (((m.dirs.filter (fun d=> !special d)).map g).sum)≤64 at total
  linarith only [h,total]

private theorem remaining_table (D : Data) (w : LoadWindow D)
    (p : ThirdLayer.Site) (hp : p∈D.sites) (d : Direction) (t : Test)
    (ht : t∈remainingSlots p (keepForced d) (D.model).dirs) : 0≤referenceSlot D t := by
  obtain ⟨e,he,k⟩:=List.mem_flatMap.mp ht
  cases f : keepForced d e with
  | true => simp [f] at k
  | false =>
    simp only [f,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact (reference_slot_bounds D w p e hp he (keepForced_full d e f) _).1

/-- The independent reference expansion of all unretained ordinary slots
of two actual host roots has kth unsigned coefficient at most 256ᵏ/k!.
The constant includes both labels and both roots. -/
theorem square_ordinary_factorial (D : Data) (w : LoadWindow D)
    (p q : ThirdLayer.Site) (hp : p∈D.sites) (hq : q∈D.sites) (d e : Direction) (k : ℕ) :
    let J:=remainingSlots p (keepForced d) (D.model).dirs++remainingSlots q (keepForced e) (D.model).dirs
    (Bonferroni.factorial k:ℚ)*Bonferroni.elementary (J.map (referenceSlot D)) k≤(256:ℚ)^k := by
  intro J
  have nn : ∀x∈J.map (referenceSlot D),0≤x := by
    intro x hx;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
    exact (List.mem_append.mp ht).elim (remaining_table D w p hp d t) (remaining_table D w q hq e t)
  have tot : (J.map (referenceSlot D)).sum≤256 := by
    simp only [J,List.map_append,List.sum_append]
    linarith only [slot_sum D w p hp d,slot_sum D w q hq e]
  exact (Bonferroni.elementary_factorial_bound _ nn k).trans (pow_le_pow_left₀ (List.sum_nonneg nn) tot k)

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

private theorem tagged_prob (x y : ℚ) (a : 0≤x ∧ x≤1) (b : 0≤y ∧ y≤1) :
    0≤x*y ∧ x*y≤1 := ⟨mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem filtered_reference_cap (D : Data) (w : LoadWindow D) (p : ThirdLayer.Site) (hp : p∈D.sites) (policy : Policy)
    (ds : List Direction) (sub : ds.Sublist (D.model).dirs) :
    |filteredReference (D.model) p policy ds|≤referenceCap D.H := by
  have gate (a) : |1-D.model.occupancy a|≤1 := by
    have zero:=occupancy_nonnegative D w.width w.first.1 w.second.1 a
    change |1-D.occupancy a|≤1
    rw [abs_of_nonneg (sub_nonneg.mpr (w.trial a))]
    linarith only [zero]
  let m:=D.model
  let z : Direction:=match policy with | .free => (0,0) | .fixed d _ | .partner d _ _ => d
  let f (d : Direction):=match policy with
    | .free=>m.freeResponse d p
    | .fixed d' F=>if d=d' then m.response d p F true none else m.freeResponse d p
    | .partner d' i u=>if d=d' then m.partnerResponse d p i u else m.freeResponse d p
  let C:=9*D.H^2
  have h1 : 1≤D.H:=by linarith only [w.width]
  have h0:=zero_le_one.trans h1
  have c1 : 1≤C:=by dsimp only [C];nlinarith only [one_le_pow₀ h1 (n:=2)]
  have b0 : 0≤9*D.H:=by linarith only [h0]
  have bC : 9*D.H≤C:=by dsimp only [C];nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have kk (d u v : ThirdLayer.Site) : |m.K d u v|≤D.H := by
    have k:=model_kernel_bounds D w.width d u v
    exact (abs_of_nonneg k.1).le.trans k.2
  have ff (d : Direction) (a : ThirdLayer.Site) (r : LineRecords.Record ThirdLayer.Site) (forced : Option Bool) :
      |m.response d a r true forced|≤9*D.H := (reference_trial_contract m gate d a r forced).trans ((response_cap D w d a r).2)
  have free (d) (hd : d∈m.dirs) : |m.freeResponse d p|≤C := by
    have l:=model_lambda D w.positive d p hd
    exact (exper_cap (m.line d p) _ _ _ _ (m.K d) _ (tagged_prob _ _ w.first l) (tagged_prob _ _ w.second l) h1 b0 (kk d) (fun r=>ff d p r none)).trans_eq (by dsimp [C]; ring)
  have part (d) (hd : d∈m.dirs) (i : Bool) (u : ThirdLayer.Site) : |m.partnerResponse d p i u|≤C := by
    have pr:=tagged_prob (if i then D.α else D.β) _ (by split;exact w.first;exact w.second) (model_lambda D w.positive d p hd)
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
    rw [same,ordinary_response_exact D w.positive w.window.positiveR p d hp hd sp,abs_mul]
    have g:=local_ordinary D w.window w.positive p d hp hd sp
    have one (i : Bool) : |1-referenceSlot D ⟨p,d,i⟩|≤1:=by
      have b:=reference_slot_bounds D w p d hp hd sp i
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
  have count := (sub.filter (keepForced z)).length_le.trans (kept_count (R D.n) z)
  have whole:=(prod ds (fun _ h=>sub.subset h)).trans (pow_le_pow_right₀ c1 count)
  change |Nibble.product (ds.map f)/(2*m.G p)|≤_
  rw [div_eq_mul_inv,abs_mul,mul_comm]
  exact mul_le_mul (model_denominator D w.window w.positive w.first w.second p hp) whole (abs_nonneg _) (by positivity)


def retainedPartner (D : Data) (d : Direction) (e : Chord) : ℚ :=
  D.α*retainedReference D.model e.1 (.partner d false e.2) d +
    D.β*retainedReference D.model e.1 (.partner d true e.2) d

theorem retained_partner_cap (D : Data) (w : LoadWindow D)
    (d : Direction) (e : Chord) (hp : e.1∈D.sites) :
    |retainedPartner D d e|≤2*referenceCap D.H := by
  let m:=D.model
  let ds:=m.dirs.filter (keepForced d)
  let V (l : Bool):=filteredReference m e.1 (.partner d l e.2) ds
  have cap (l) : |V l|≤referenceCap D.H:=filtered_reference_cap D w e.1 hp _ ds List.filter_sublist
  change |D.α*V false+D.β*V true|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg w.first.1,abs_of_nonneg w.second.1,two_mul]
  exact add_le_add ((mul_le_mul w.first.2 (cap false) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    ((mul_le_mul w.second.2 (cap true) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

end
end NoFourCircle.HostThird
