import NoFourOnACircleV3_2_TwoAxisRoots
/-! # A shared vacancy tested by two first-layer compulsory partners
A single occupied probe has a first endpoint z and second endpoint w.
The error argument distinguishes repeated endpoints, unintended heavy
lines, and the regular four-site terms. -/
namespace NoFourCircle.ThirdLayer.SharedProbe
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def near (D : Finset Direction) (x y : Site) := x=y ∨ ∃d∈D,aligned d x y=true

private theorem sym (D : Finset Direction) (x y : Site) : near D x y ↔ near D y x := by
  have aa (d : Direction) : aligned d x y=true ↔ aligned d y x=true := by
    simp only [aligned,decide_eq_true_eq]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro (h|⟨d,hd,k⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨d,hd,(aa d).1 k⟩
  · rintro (h|⟨d,hd,k⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨d,hd,(aa d).2 k⟩

private def hit {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (P : Ω→Prop) : ℚ :=
  ∑o∈O, if P o then μ o else 0

/-- Probability that the specified first-layer set is present, together
with all specified second-layer sites. -/
def prob {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (I Q : Finset Site) := hit O μ (fun o=>(∀x∈I,x∈S o) ∧ ∀y∈Q,y∈T o)

/-- The one-second-site compatibility condition. Old chords to one
second site have distinct bisectors automatically. -/
def Compatible (D : Finset Direction) (I : Finset Site) (w : Site) :=
  w∉I ∧ ∀x∈I,∀y∈I,x≠y → ¬near D x y

theorem one_target_axes {u v w : Site} (h : ProbeGraph.axisOf u w=ProbeGraph.axisOf v w) :
    u=v := by
  rw [ProbeGraph.axis_symmetric u w,ProbeGraph.axis_symmetric v w] at h
  exact ProbeGraph.opposite_unique h

private def fixed (o : List Site) (u v : Site) : ℚ := if u∈o ∧ v∈o then 1 else 0

/-- Signed expansion on the actual two layers; the common vacancy is
expanded once, before any approximation or omission. -/
theorem actual_expansion {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (heavy : Site→Site→Bool) (a : Axis) (u v : Site)
    (gridS : ∀o∈O, ∀x∈S o,x∈grid n) (gridT : ∀o∈O, ∀x∈T o,x∈grid n)
    (unique : ∀o∈O,∀e∈reflectedPairs (grid n) heavy a,∀f∈reflectedPairs (grid n) heavy a,
          e.1∈S o→e.2∈T o→f.1∈S o→f.2∈T o→e=f) :
    (∑o∈O, μ o*fixed (S o) u v*vacancy heavy (S o) (T o) a)=
      prob O μ S T {u,v} ∅ -
        ∑g∈reflectedPairs (grid n) heavy a,prob O μ S T {u,v,g.1} {g.2} := by
  let A := reflectedPairs (grid n) heavy a
  let k o (g : Chord) : ℚ := if u∈S o ∧ v∈S o ∧ g.1∈S o ∧ g.2∈T o then μ o else 0
  have pt (o) (ho : o∈O) : μ o*fixed (S o) u v*vacancy heavy (S o) (T o) a=
      (if u∈S o ∧ v∈S o then μ o else 0)-∑g∈A,k o g := by
    have vac := one_minus_vacancy (grid n) heavy a (S o) (T o) (gridS _ ho) (gridT _ ho) (unique _ ho)
    change 1-vacancy heavy (S o) (T o) a=A.sum (singleHit (S o) (T o)) at vac
    by_cases uv : u∈S o ∧ v∈S o
    · have e (g : Chord) : k o g = μ o*singleHit (S o) (T o) g := by
        simp [k,uv.1,uv.2,singleHit,mul_ite]
      simp only [fixed,if_pos uv,mul_one]
      simp_rw [e]
      rw [←Finset.mul_sum,←vac]
      ring
    · have no (g : Chord) : k o g=0 := by
        apply if_neg
        intro h;exact uv ⟨h.1,h.2.1⟩
      simp [fixed,uv,no]
  calc
    _ = ∑o∈O,((if u∈S o ∧ v∈S o then μ o else 0)-∑g∈A,k o g) :=
      Finset.sum_congr rfl pt
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=O) (t:=A)]
      simp [A,prob,hit,k,and_assoc]

private def extra (D : Finset Direction) (u v : Site) (g : Chord) :=
  near D u g.1 ∨ near D u g.2 ∨ near D v g.1 ∨ near D v g.2
private def repeatSite (u v : Site) (g : Chord) :=
  u=g.1 ∨ u=g.2 ∨ v=g.1 ∨ v=g.2

private theorem repeat_count {n : ℕ} {heavy : Site→Site→Bool} {a : Axis} (u v : Site) :
    ((reflectedPairs (grid n) heavy a).filter (repeatSite u v)).card ≤ 4 := by
  let A := reflectedPairs (grid n) heavy a
  let label := fun b : Bool=>if b then u else v
  let L := fun j : Bool×Bool=>A.filter (fun g=>endpoint j.1 g = label j.2)
  have one (j : Bool×Bool) : (L j).card≤1 := by
    apply Finset.card_le_one.mpr
    intro g hg f hf
    exact endpoint_injective j.1 (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hf).1
      ((Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hf).2.symm)
  have sub : A.filter (repeatSite u v) ⊆ Finset.univ.biUnion L := by
    intro g hg
    obtain ⟨p,h|h|h|h⟩ := Finset.mem_filter.mp hg
    · exact Finset.mem_biUnion.mpr ⟨(false,true),Finset.mem_univ _,Finset.mem_filter.mpr ⟨p,h.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(true,true),Finset.mem_univ _,Finset.mem_filter.mpr ⟨p,h.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(false,false),Finset.mem_univ _,Finset.mem_filter.mpr ⟨p,h.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(true,false),Finset.mem_univ _,Finset.mem_filter.mpr ⟨p,h.symm⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (by simpa using Finset.sum_le_sum (s:=(Finset.univ:Finset (Bool×Bool))) (fun j _=>one j)))

private theorem extra_count (n : ℕ) (heavy : Site→Site→Bool) (a : Axis) (D : Finset Direction)
    (nz : ∀d∈D,d≠(0,0)) (e f : Chord) :
    ((reflectedPairs (grid n) heavy a).filter (extra D e.2 f.2)).card≤8*(1+D.card*n) := by
  let A := reflectedPairs (grid n) heavy a
  have sub : A.filter (extra D e.2 f.2) ⊆
      (A.filter (Exceptional D e)) ∪ (A.filter (Exceptional D f)) := by
    intro g hg
    obtain ⟨p,h|h|h|h⟩ := Finset.mem_filter.mp hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p,true,false,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p,true,true,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p,true,false,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p,true,true,h⟩)
  have z := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b := Nat.add_le_add (exceptional_per_root n D nz heavy a e) (exceptional_per_root n D nz heavy a f)
  exact z.trans (b.trans_eq (by omega))

/-- The first-only two-site and single-second-site pieces of Lemma 3.1,
together with its coarse spread consequence. The kernel is one away
from heavy incidences. Only patterns of total cardinality at most four
occur below. The second label has only one site, hence the distinct-axis
condition in the original compatibility definition follows by
`one_target_axes`. -/
structure PatternData {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (D : Finset Direction) (n : ℕ) (α β U err : ℚ) (kernel : Site→Site→ℚ) : Prop where
  mass : ∀o∈O,0≤μ o
  labels : ∀o∈O,∀p∈S o,p∉T o
  kernelBound : ∀p q,0≤kernel p q ∧ kernel p q≤U
  ordinary : ∀p q,¬near D p q → kernel p q=1
  firstPair : ∀u∈grid n,∀v∈grid n,¬near D u v → |prob O μ S T {u,v} ∅-(α/n)^2|≤err/(n:ℚ)^2
  oneSecond : ∀(I : Finset Site) (w : Site), I⊆grid n → w∈grid n → I.card≤3 → Compatible D I w →
    |prob O μ S T I {w}-(α/n)^I.card*(β/n)*(I.prod (fun p=>kernel p w))|≤ err/(n:ℚ)^(I.card+1)
  spread : ∀(I : Finset Site) (w : Site), I.card≤3 →
    prob O μ S T I {w}≤ (U/n)^(I.card+1)

private theorem data_nonneg {Ω : Type*} {O : Finset Ω} {μ : Ω→ℚ} {S T : Ω→List Site}
    {D : Finset Direction} {n : ℕ} {α β U err : ℚ} {ker : Site→Site→ℚ}
    (L : PatternData O μ S T D n α β U err ker) (I Q : Finset Site) : 0≤prob O μ S T I Q := by
  apply Finset.sum_nonneg
  intro o ho
  split <;> first | exact L.mass _ ho | exact le_rfl

private theorem label_conflict {Ω : Type*} {O : Finset Ω} {μ : Ω→ℚ} {S T : Ω→List Site}
    {D : Finset Direction} {n : ℕ} {α β U err : ℚ} {ker : Site→Site→ℚ}
    (L : PatternData O μ S T D n α β U err ker) {I : Finset Site} {w : Site} (hw : w∈I) :
    prob O μ S T I {w}=0 := by
  apply Finset.sum_eq_zero
  intro o ho
  apply if_neg
  rintro ⟨f,s⟩
  exact L.labels o ho w (f w hw) (s w (Finset.mem_singleton_self w))

private theorem clean_pattern {Ω : Type*} {O : Finset Ω} {μ : Ω→ℚ} {S T : Ω→List Site}
    {D : Finset Direction} {n : ℕ} {α β U err : ℚ} {ker : Site→Site→ℚ}
    (L : PatternData O μ S T D n α β U err ker) {u v z w : Site}
    (ug : u∈grid n) (vg : v∈grid n) (zg : z∈grid n) (wg : w∈grid n)
    (uv : ¬near D u v) (zw : z≠w) (clean : ¬extra D u v (z,w)) :
    |prob O μ S T {u,v,z} {w}-(α/n)^3*(β/n)*ker z w|≤err/(n:ℚ)^4 := by
  have a : ¬near D u z := fun h=>clean (Or.inl h)
  have b : ¬near D u w := fun h=>clean (Or.inr (Or.inl h))
  have c : ¬near D v z := fun h=>clean (Or.inr (Or.inr (Or.inl h)))
  have d : ¬near D v w := fun h=>clean (Or.inr (Or.inr (Or.inr h)))
  have uv' : u≠v := fun h=>uv (Or.inl h)
  have uz : u≠z := fun h=>a (Or.inl h)
  have vz : v≠z := fun h=>c (Or.inl h)
  have uw : u≠w := fun h=>b (Or.inl h)
  have vw : v≠w := fun h=>d (Or.inl h)
  have card : ({u,v,z}:Finset Site).card=3 := by simp [uv',uz,vz]
  have comp : Compatible D {u,v,z} w := by
    refine ⟨by simp [Ne.symm uw,Ne.symm vw,Ne.symm zw],?_⟩
    intro i hi j hj ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with eq|eq|eq <;> subst j
    all_goals first | exact (ne rfl).elim | exact uv | exact a | exact c |
          exact fun h=>uv ((sym _ _ _).1 h) | exact fun h=>a ((sym _ _ _).1 h) |
          exact fun h=>c ((sym _ _ _).1 h)
  have fin := L.oneSecond {u,v,z} w (by
    intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption) wg (by omega) comp
  simpa [card,uv',uz,vz,L.ordinary _ _ b,L.ordinary _ _ d] using fin

private theorem probe_envelope {Ω : Type*} {O : Finset Ω} {μ : Ω→ℚ} {S T : Ω→List Site}
    {D : Finset Direction} {n : ℕ} {α β U err : ℚ} {ker : Site→Site→ℚ}
    (L : PatternData O μ S T D n α β U err ker) (np : 0<n) (u1 : 1≤U)
    (aa : 0≤α ∧ α≤1) (bb : 0≤β ∧ β≤1) {u v z w : Site}
    (ug : u∈grid n) (vg : v∈grid n) (zg : z∈grid n) (wg : w∈grid n) (uv : ¬near D u v)
    (zw : z≠w) :
    let loss := |prob O μ S T {u,v,z} {w}-(α/n)^3*(β/n)*ker z w|
    loss≤(if repeatSite u v (z,w) then 2*U^4/(n:ℚ)^3 else 0)+
      (if extra D u v (z,w) then 2*U^4/(n:ℚ)^4 else 0)+err/(n:ℚ)^4 := by
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have u0 : 0≤U := (by norm_num : (0:ℚ)≤1).trans u1
  have er0 := (abs_nonneg _).trans (L.firstPair u ug v vg uv)
  have err0 : 0≤err := by simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos nr)).1 er0
  have f0 : 0≤err/(n:ℚ)^4 := div_nonneg err0 (by positivity)
  have first0 : 0≤prob O μ S T {u,v,z} {w} := data_nonneg L _ _
  have k := L.kernelBound z w
  have num : 0≤α^3*β*ker z w := mul_nonneg (mul_nonneg (pow_nonneg aa.1 _) bb.1) k.1
  have num' : α^3*β*ker z w≤U^4 := by
    have P := mul_le_mul (pow_le_pow_left₀ aa.1 aa.2 3) bb.2 bb.1 (by norm_num : (0:ℚ)≤1^3)
    have V := mul_le_mul_of_nonneg_right (show α^3*β≤1 by simpa using P) k.1
    have h : U≤U^4 := by simpa only [pow_one] using pow_le_pow_right₀ u1 (by decide : 1≤4)
    rw [one_mul] at V
    exact V.trans (k.2.trans h)
  have scaleid : (α/n)^3*(β/n)*ker z w=(α^3*β*ker z w)/(n:ℚ)^4 := by
    field_simp
  let L3 := U^4/(n:ℚ)^3
  let L4 := U^4/(n:ℚ)^4
  have L4p : 0≤L4 := by dsimp [L4]; positivity
  have sub : L4≤L3 := div_le_div_of_nonneg_left (by positivity) (pow_pos nr _) (pow_le_pow_right₀ n1 (by decide))
  have ref0 : 0≤(α/n)^3*(β/n)*ker z w := scaleid ▸ div_nonneg num (by positivity)
  have refHi : (α/n)^3*(β/n)*ker z w≤L4 := scaleid ▸ div_le_div_of_nonneg_right num' (by positivity)
  have tri : |prob O μ S T {u,v,z} {w}-(α/n)^3*(β/n)*ker z w| ≤
      prob O μ S T {u,v,z} {w} + L4 := by
    rw [abs_le]
    constructor <;> linarith only [first0,ref0,refHi,L4p]
  have uv' : u≠v := fun h=>uv (Or.inl h)
  have U3 : (U/(n:ℚ))^3 ≤ L3 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ u1 (by decide : 3≤4)) (by positivity)
  have eq4 : (U/(n:ℚ))^4=L4 := div_pow _ _ _
  dsimp only
  by_cases re : repeatSite u v (z,w)
  · have ex : extra D u v (z,w) := by
      rcases re with h|h|h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rw [if_pos re,if_pos ex]
    have p3 : prob O μ S T {u,v,z} {w}≤L3 := by
      rcases re with h|h|h|h
      · change u=z at h; subst z
        have card : ({u,v,u}:Finset Site).card=2 := by simp [uv',Ne.symm uv']
        simpa only [card,show 2+1=3 by decide] using (L.spread {u,v,u} w (by omega)).trans
          (by rw [card];exact U3)
      · change u=w at h; rw [←h,label_conflict L (by simp)]
        exact L4p.trans sub
      · change v=z at h; subst z
        have card : ({u,v,v}:Finset Site).card=2 := by simp [uv']
        simpa only [card,show 2+1=3 by decide] using (L.spread {u,v,v} w (by omega)).trans
          (by rw [card];exact U3)
      · change v=w at h; rw [←h,label_conflict L (by simp)]
        exact L4p.trans sub
    simp only [mul_div_assoc] at *
    dsimp [L3,L4] at p3 tri L4p sub
    linarith only [p3,tri,sub,L4p,f0]
  · rw [if_neg re,zero_add]
    by_cases ex : extra D u v (z,w)
    · rw [if_pos ex]
      have uz : u≠z := fun h=>re (Or.inl h)
      have vz : v≠z := fun h=>re (Or.inr (Or.inr (Or.inl h)))
      have card : ({u,v,z}:Finset Site).card=3 := by simp [uv',uz,vz]
      have p4 := (L.spread {u,v,z} w (by omega)).trans (show (U/n)^(({u,v,z}:Finset Site).card+1)≤L4 by rw [card];exact eq4.le)
      simp only [mul_div_assoc] at *
      dsimp [L4] at p4 tri
      linarith only [tri,p4,f0]
    · simpa only [if_neg ex,zero_add] using clean_pattern L ug vg zg wg uv zw ex

def observed {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (heavy : Site→Site→Bool) (a : Axis) (u v : Site) : ℚ :=
  ∑o∈O, μ o*fixed (S o) u v*vacancy heavy (S o) (T o) a

def referenceOccupancy (n : ℕ) (heavy : Site→Site→Bool) (a : Axis)
    (α β : ℚ) (ker : Site→Site→ℚ) :=
  ∑g∈reflectedPairs (grid n) heavy a,(α/n)*(β/n)*ker g.1 g.2

theorem fixed_partners {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (np : 0<n) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (heavy : Site→Site→Bool) (a : Axis) (α β U err : ℚ) (aa : 0≤α ∧ α≤1) (bb : 0≤β ∧ β≤1)
    (u1 : 1≤U) (ker : Site→Site→ℚ) (L : PatternData O μ S T D n α β U err ker)
    (gridS : ∀o∈O, ∀x∈S o,x∈grid n) (gridT : ∀o∈O, ∀x∈T o,x∈grid n)
    (unique : ∀o∈O,∀e∈reflectedPairs (grid n) heavy a,∀f∈reflectedPairs (grid n) heavy a,
          e.1∈S o→e.2∈T o→f.1∈S o→f.2∈T o→e=f)
    (e f : Chord) (eg : e.2∈grid n) (fg : f.2∈grid n) (reg : ¬Exceptional D e f) :
    |observed O μ S T heavy a e.2 f.2-(α/n)^2*(1-referenceOccupancy n heavy a α β ker)| ≤
      (2*err+(24+16*(D.card:ℚ))*U^4/n)/(n:ℚ)^2 := by
  let A := reflectedPairs (grid n) heavy a
  let u := e.2
  let v := f.2
  let r := 2*U^4/(n:ℚ)^3
  let h := 2*U^4/(n:ℚ)^4
  let minErr := err/(n:ℚ)^4
  let actual := fun g : Chord=>prob O μ S T {u,v,g.1} {g.2}
  let lead := fun g : Chord=>(α/n)^3*(β/n)*ker g.1 g.2
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have u0 : 0≤U := (by norm_num : (0:ℚ)≤1).trans u1
  have uv : ¬near D u v := fun ex=>reg ⟨true,true,ex⟩
  have qe := L.firstPair _ eg _ fg uv
  have er0 : 0≤err := by simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos nr)).1 ((abs_nonneg _).trans qe)
  have r0 : 0≤r := by dsimp [r]; positivity
  have h0 : 0≤h := by dsimp [h]; positivity
  have m0 : 0≤minErr := by dsimp [minErr]; exact div_nonneg er0 (by positivity)
  have bound (g : Chord) (hg : g∈A) : |actual g-lead g| ≤
      (if repeatSite u v g then r else 0)+(if extra D u v g then h else 0)+minErr :=
    probe_envelope L np u1 aa bb eg fg ((mem_pairs _ _ _ _).1 hg).1 ((mem_pairs _ _ _ _).1 hg).2.1 uv ((mem_pairs _ _ _ _).1 hg).2.2.1
  have prune := (Finset.abs_sum_le_sum_abs (fun g=>actual g-lead g) A).trans (Finset.sum_le_sum bound)
  rw [Finset.sum_sub_distrib] at prune
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at prune
  have c1 : ((A.filter (repeatSite u v)).card:ℚ)≤4 := by exact_mod_cast repeat_count (n:=n) (heavy:=heavy) (a:=a) u v
  have c2 : ((A.filter (extra D u v)).card:ℚ)≤8*(1+(D.card:ℚ)*n) := by exact_mod_cast extra_count n heavy a D nz e f
  have c3 : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) heavy a).trans (grid_card n)
  have pr := prune.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right c1 r0)
    (mul_le_mul_of_nonneg_right c2 h0)) (mul_le_mul_of_nonneg_right c3 m0))
  have cp : (α/n)^2*referenceOccupancy n heavy a α β ker = A.sum lead := by
    unfold referenceOccupancy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [lead]
    ring
  have ev := actual_expansion O μ S T n heavy a u v gridS gridT unique
  change observed O μ S T heavy a u v=prob O μ S T {u,v} ∅-A.sum actual at ev
  change |observed O μ S T heavy a u v-(α/n)^2*(1-referenceOccupancy n heavy a α β ker)|≤_
  rw [ev,mul_sub,mul_one,cp]
  have delta : prob O μ S T {u,v} ∅-A.sum actual-((α/n)^2-A.sum lead) =
      (prob O μ S T {u,v} ∅-(α/n)^2)-(A.sum actual-A.sum lead) := by ring
  rw [delta]
  have combine := (abs_sub _ _).trans (add_le_add qe pr)
  apply combine.trans
  dsimp only [r,h,minErr]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr n1) (pow_nonneg u0 4)]

/-- The two-root regular sum with two first-layer partners and one shared
axis vacancy, normalized as in the bisector second moment. The bound
uses only the stated instances of Lemma 3.1 (at most four sites) and the
finite-layer/coarse-spread properties. -/
theorem regular_two_partner_vacancy {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (n : ℕ) (np : 0<n) (D : Finset Direction) (nz : ∀d∈D,d≠(0,0))
    (heavy : Site→Site→Bool) (a : Axis) (α β U err : ℚ) (aa : 0≤α ∧ α≤1) (bb : 0≤β ∧ β≤1)
    (u1 : 1≤U) (ker : Site→Site→ℚ) (L : PatternData O μ S T D n α β U err ker) (err0 : 0≤err)
    (gridS : ∀o∈O, ∀x∈S o,x∈grid n) (gridT : ∀o∈O, ∀x∈T o,x∈grid n)
    (unique : ∀o∈O,∀e∈reflectedPairs (grid n) heavy a,∀f∈reflectedPairs (grid n) heavy a,
          e.1∈S o→e.2∈T o→f.1∈S o→f.2∈T o→e=f) :
    let A := reflectedPairs (grid n) heavy a
    let expected := (α/n)^2*(1-referenceOccupancy n heavy a α β ker)
    retained D A (fun e f=>|observed O μ S T heavy a e.2 f.2-expected|)/(n:ℚ)^2 ≤
      2*err+(24+16*(D.card:ℚ))*U^4/n := by
  let A := reflectedPairs (grid n) heavy a
  let expected := (α/n)^2*(1-referenceOccupancy n heavy a α β ker)
  let V := 2*err+(24+16*(D.card:ℚ))*U^4/n
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have v0 : 0≤V := by dsimp [V]; positivity
  have w0 : 0≤V/(n:ℚ)^2 := div_nonneg v0 (sq_nonneg _)
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count (grid n) heavy a).trans (grid_card n)
  have inner (e) (he : e∈A) :
      (∑f∈A.filter (fun f=>f≠e ∧ ¬Exceptional D e f), |observed O μ S T heavy a e.2 f.2-expected|)≤V := by
    let G := A.filter (fun f=>f≠e ∧ ¬Exceptional D e f)
    have q := Finset.sum_le_sum (s:=G) (fun f hf=>fixed_partners O μ S T n np D nz heavy a α β U err aa bb u1 ker L
      gridS gridT unique e f ((mem_pairs _ _ _ _).1 he).2.1 ((mem_pairs _ _ _ _).1 (Finset.mem_filter.mp hf).1).2.1 (Finset.mem_filter.mp hf).2.2)
    rw [Finset.sum_const,nsmul_eq_mul] at q
    have cnt : (G.card:ℚ)≤(n:ℚ)^2 := (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ A) : (G.card:ℚ)≤A.card).trans sz
    exact q.trans ((mul_le_mul_of_nonneg_right cnt w0).trans_eq (by field_simp))
  have sum := Finset.sum_le_sum inner
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  exact sum.trans ((mul_le_mul_of_nonneg_right sz v0).trans_eq (mul_comm _ _))
end
end NoFourCircle.ThirdLayer.SharedProbe
