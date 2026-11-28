import NoFourOnACircleV3_2_RegionalSampler
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A single finite probability space for all two-colour patterns -/
namespace NoFourCircle.TwoColourPopulation
open FirstLineGraph FirstSource SecondGraph FiniteTypedHypergraph NibbleProcess PaperScale SecondMatching
open RootTestVariance RowConditional SourceMatching
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Atom indices retain any multiplicity created by random branching. -/
structure Population (α : Type) where
  Ω : Type
  [finite : Fintype Ω]
  outcome : Ω → α
  mass : Ω → ℚ
  nonneg : ∀i,0≤mass i
  total : ∑i,mass i=1
attribute [instance] Population.finite

def Population.average {α} (P : Population α) (f : α→ℚ) := ∑i,P.mass i*f (P.outcome i)

def single {α : Type} (a : α) : Population α :=
  ⟨Unit,fun _=>a,fun _=>1,by simp,by simp⟩

@[simp] theorem single_average {α : Type} (a : α) (f : α→ℚ) : (single a).average f=f a := by
  simp [Population.average,single]

def push {α β : Type} (P : Population α) (g : α→β) : Population β :=
  ⟨P.Ω,g ∘ P.outcome,P.mass,P.nonneg,P.total⟩

theorem push_average {α β : Type} (P : Population α) (g : α→β) (f : β→ℚ) :
    (push P g).average f=P.average (fun a=>f (g a)) := rfl

def bind {α β : Type} (P : Population α) (K : α→Population β) : Population β where
  Ω := (i : P.Ω) × (K (P.outcome i)).Ω
  outcome i := (K (P.outcome i.1)).outcome i.2
  mass i := P.mass i.1*(K (P.outcome i.1)).mass i.2
  nonneg _ := mul_nonneg (P.nonneg _) ((K _).nonneg _)
  total := by rw [Fintype.sum_sigma];simp_rw [←Finset.mul_sum,Population.total,mul_one];exact P.total

theorem bind_average {α β : Type} (P : Population α) (K : α→Population β) (f : β→ℚ) :
    (bind P K).average f=P.average (fun a=>(K a).average f) := by
  unfold Population.average bind
  rw [Fintype.sum_sigma]
  simp only [mul_assoc,Finset.mul_sum]

theorem average_scale {α : Type} (P : Population α) (c : ℚ) (f : α→ℚ) :
    P.average (fun x=>c*f x)=c*P.average f := by
  unfold Population.average;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring

/-- Use the actual Bernoulli tree as the finite space of thinning outcomes. -/
def sampled {α : Type} : Draw α→Population α
  | .pure x => single x
  | .flip p hp x y =>
    let X:=sampled x
    let Y:=sampled y
    { Ω := X.Ω ⊕ Y.Ω
      outcome := Sum.elim X.outcome Y.outcome
      mass := Sum.elim (fun i=>p*X.mass i) (fun i=>(1-p)*Y.mass i)
      nonneg := fun i=>by cases i with
                           | inl j => exact mul_nonneg hp.1 (X.nonneg j)
                           | inr j => exact mul_nonneg (sub_nonneg.mpr hp.2) (Y.nonneg j)
      total := by rw [Fintype.sum_sum_type];simp only [Sum.elim_inl,Sum.elim_inr,←Finset.mul_sum,X.total,Y.total];ring }

theorem sampled_average {α : Type} (d : Draw α) (f : α→ℚ) : (sampled d).average f=d.expect f := by
  induction d with
  | pure x => exact single_average _ _
  | flip p hp a b ha hb =>
    simp only [Population.average,sampled,Draw.expect]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc,←Finset.mul_sum]
    exact congrArg₂ (·+·) (congrArg (p*·) ha) (congrArg ((1-p)*·) hb)

def fromPrior (L : FiniteLaw GridPoint) : Population (List GridPoint) :=
  ⟨Fin L.outcomes.length,L.outcomes.get,fun i=>L.mass (L.outcomes.get i),
   fun i=>L.nonnegative _ (List.get_mem _ i),(sum_positions L.outcomes L.mass).trans L.normalized⟩

theorem prior_average (L : FiniteLaw GridPoint) (f : List GridPoint→ℚ) : (fromPrior L).average f=mean L f :=
  sum_positions L.outcomes (fun o=>L.mass o*f o)

def matched (G : FiniteTypedHypergraph) (l : G.MatchingLaw) : Population (List G.Edge) :=
  ⟨Fin l.atoms.length,fun i=>(l.atoms.get i).1,fun i=>(l.atoms.get i).2,
   fun i=>l.nonnegative _ (List.get_mem _ i),(sum_positions l.atoms Prod.snd).trans l.totalMass⟩

def branch (G : FiniteTypedHypergraph) (ys : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw) : Population (List G.Edge) :=
  if h : pass ys then push (matched _ (law ys h)) (List.map (kept ys).get) else single []

private theorem empty_evt (G : FiniteTypedHypergraph) (Q : List G.Edge) :
    occurs Q [] = (if Q.isEmpty then 1 else 0) := by cases Q <;> simp [occurs]

theorem branch_event (G : FiniteTypedHypergraph) (ys Q : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw) :
    (branch G ys pass law).average (occurs Q)=fibre G ys Q pass law := by
  by_cases h : pass ys=true
  · rw [branch,dif_pos h,push_average,fibre,dif_pos h]
    rw [←sum_positions]
    apply Finset.sum_congr rfl
    intro i _
    change ((law ys h).atoms.get i).2 * (if G.includes Q (((law ys h).atoms.get i).1.map (kept ys).get) then 1 else 0)
       = if G.includes Q (((law ys h).atoms.get i).1.map (kept ys).get) then ((law ys h).atoms.get i).2 else 0
    split <;> simp
  · rw [branch,dif_neg h,fibre,dif_neg h,single_average,empty_evt]

def layer {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) : Population (List (Site n)) :=
  if code : (G₂ n old).CodegreeCap (codeLimit n) then
    let G:=G₂ n old
    let D:=D₂ n H σ
    let check:=degreePass G (coeff (R n)) D
    let kernel:=fun ys ok=>actualKernel w old (D:ℝ) (code_monotone hn old code) lo hi ys (real_pass old D ys ok)
    bind (sampled (randomSubset (eligible old H σ) (coin old H) (coin_valid old H hp)))
      (fun ys=>branch G ys check kernel)
  else single []

theorem layer_event {n : ℕ} (w : Window n) (hn : 1≤n) (old : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (Q : List (Site n)) :
    (layer w hn old H σ hp lo hi).average (occurs Q)=actualProb w hn old H σ hp lo hi Q := by
  by_cases code : (G₂ n old).CodegreeCap (codeLimit n)
  · simp only [layer,actualProb,dif_pos code,bind_average,sampled_average,afterOld]
    congr 1;funext ys;exact branch_event _ ys Q _ _
  · rw [layer,dif_neg code,actualProb,dif_neg code,single_average]
    exact empty_evt (G₂ n old) Q

/-- There is a single outcome space for every set of old and second-layer pins. -/
def joint {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) :
    Population (List GridPoint × List GridPoint) :=
  bind (fromPrior L) (fun o=>push (layer w hn (oldSites n o) H σ hp lo hi) (fun ys=>(o,ys.map label)))

private theorem labeled_event {n : ℕ} (Q ys : List (Site n)) : occurs (Q.map label) (ys.map label)=occurs Q ys := by
  unfold occurs
  congr 1
  apply propext
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h a ha;obtain ⟨b,hb,eq⟩:=List.mem_map.mp (h _ (List.mem_map.mpr ⟨a,ha,rfl⟩));exact label_inj eq ▸ hb
  · intro h x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx;exact List.mem_map.mpr ⟨a,h a ha,rfl⟩

theorem joint_event {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (I : List GridPoint) (Q : List (Site n)) :
    (joint w hn L H σ hp lo hi).average (fun o=>occurs I o.1*occurs (Q.map label) o.2)=
      mean L (fun o=>occurs I o * actualProb w hn (oldSites n o) H σ hp lo hi Q) := by
  simp only [joint,bind_average,push_average,labeled_event,average_scale,layer_event,prior_average]
end
end NoFourCircle.TwoColourPopulation
