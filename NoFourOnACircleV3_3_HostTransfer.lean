import NoFourOnACircleV3_3_HostTwoLayerTheorem
import NoFourOnACircleV3_2_SignedBridge
import NoFourOnACircleV3_2_ProbeCost

/-! # Exact transfer from the actual host population to signed polynomials -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstLineGraph FirstSource PaperScale PaperPattern
open RootTestVariance RootTestGeometry RowConditional
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- These are the actual outputs of the single physical host experiment. -/
def first {c n host} (E : HostPopulation.Construction c n host) (i : E.population.Ω) : List ThirdLayer.Site :=
  (E.population.outcome i).1.map loc

def second {c n host} (E : HostPopulation.Construction c n host) (i : E.population.Ω) : List ThirdLayer.Site :=
  (E.population.outcome i).2.map loc

def atoms {c n host} (E : HostPopulation.Construction c n host) : Finset E.population.Ω :=
  Finset.univ.filter (fun i => 0 < E.population.mass i)

def QueryCompatible (n : ℕ) (host : Finset GridPoint) (I Q : Finset ThirdLayer.Site) :=
  TwoColourPopulation.PaperCompatible n (R n) (I.image point) (Q.image point) ∧
    I.image point ⊆ host ∧ Q.image point ⊆ host

/-- Leading term with actual host ranks and exact zero outside the host. -/
def leading (n : ℕ) (host : Finset GridPoint) (α β H : ℚ) (I Q : Finset ThirdLayer.Site) : ℚ :=
  if QueryCompatible n host I Q then
    (α/n)^I.card * (β/n)^Q.card * HostAverage.kernels n host H (I.toList.map point) (Q.toList.map point)
  else 0

theorem physical_average {c n host} (E : HostPopulation.Construction c n host) (I Q : Finset ThirdLayer.Site) :
    SharedProbe.prob (atoms E) E.population.mass (first E) (second E) I Q =
      E.population.average (fun o=>occurs (I.toList.map point) o.1*occurs (Q.toList.map point) o.2) := by
  have eq (A : Finset ThirdLayer.Site) (g : List GridPoint) :
      occurs (A.toList.map point) g=(if ∀x∈A,x∈g.map loc then 1 else 0) := by
    have mem (x : ThirdLayer.Site) : point x∈g ↔ x∈g.map loc := by
      constructor
      · intro h;exact List.mem_map.mpr ⟨point x,h,rfl⟩
      · rintro h;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact hp
    simp [occurs,mem]
  change (∑i∈(atoms E),@ite ℚ ((∀x∈I,x∈(first E) i) ∧ (∀x∈Q,x∈(second E) i)) (Classical.propDecidable _) (E.population.mass i) 0)=_
  unfold Population.average atoms
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [eq,eq]
  change (if 0<E.population.mass j then (@ite ℚ ((∀x∈I,x∈(first E) j) ∧ (∀x∈Q,x∈(second E) j))
      (Classical.propDecidable _) (E.population.mass j) 0) else 0)=
    E.population.mass j*((if ∀x∈I,x∈(first E) j then 1 else 0)*(if ∀x∈Q,x∈(second E) j then 1 else 0))
  by_cases pos : 0<E.population.mass j
  · rw [if_pos pos]
    by_cases a : ∀x∈I,x∈(first E) j
    · by_cases b : ∀x∈Q,x∈(second E) j
      · rw [if_pos ⟨a,b⟩,if_pos a,if_pos b,mul_one,mul_one]
      · rw [if_neg (fun h=>b h.2),if_pos a,if_neg b,mul_zero,mul_zero]
    · rw [if_neg (fun h=>a h.1),if_neg a,zero_mul,mul_zero]
  · have z:=le_antisymm (le_of_not_gt pos) (E.population.nonneg j)
    simp [z]

theorem physical_leading {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (I Q : Finset ThirdLayer.Site) {k : ℕ} (small : I.card+Q.card≤k) (cap : k≤R n) :
    ((|SharedProbe.prob (atoms E) E.population.mass (first E)
      (second E) I Q-leading n host E.α E.β E.H I Q|:ℚ):ℝ) ≤
      envelope n E.H k/(n:ℝ)^(I.card+Q.card) := by
  let t:=I.card+Q.card
  let A:=I.toList.map point
  let B:=Q.toList.map point
  have obs : SharedProbe.prob (atoms E) E.population.mass (first E)
      (second E) I Q=E.prob A B := physical_average E I Q
  have ia : A.length=I.card := by simp [A]
  have qb : B.length=Q.card := by simp [B]
  have setA : A.toFinset=I.image point := by ext x;simp [A]
  have setB : B.toFinset=Q.image point := by ext x;simp [B]
  have z:=law A B (I.nodup_toList.map point_inj) (Q.nodup_toList.map point_inj) (by rw [ia,qb];exact small.trans cap)
  rw [setA,setB] at z
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have pos:=pow_pos np t
  have non : 0≤envelope n E.H k := mul_nonneg (Real.rpow_nonneg np.le _) (Real.exp_pos _).le
  rw [obs]
  by_cases good : QueryCompatible n host I Q
  · have pg : PaperCompatible n (R n) (I.image point) (Q.image point) ∧
        (∀ p ∈ A, p ∈ host) ∧ (∀ p ∈ B, p ∈ host) := by
      refine ⟨good.1, ?_, ?_⟩
      · intro p hp; exact good.2.1 (setA ▸ List.mem_toFinset.mpr hp)
      · intro p hp; exact good.2.2 (setB ▸ List.mem_toFinset.mpr hp)
    rw [if_pos pg,ia,qb] at z
    rw [leading,if_pos good]
    let K:=HostAverage.kernels n host E.H A B
    let ρ:=E.prob A B
    have eq : (n:ℚ)^t*(ρ-(E.α/n)^I.card*(E.β/n)^Q.card*K)=
        (n:ℚ)^t*ρ-E.α^I.card*E.β^Q.card*K := by
      dsimp only [t]
      have p : (n:ℚ)≠0 := by exact_mod_cast np.ne'
      rw [mul_sub,pow_add,div_pow,div_pow];field_simp
    change ((|(n:ℚ)^t*ρ-E.α^I.card*E.β^Q.card*K|:ℚ):ℝ)≤envelope n E.H t at z
    rw [←eq,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at z
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact z.trans (envelope_mono n (by exact_mod_cast E.width) small)
  · have pg : ¬(PaperCompatible n (R n) (I.image point) (Q.image point) ∧
        (∀ p ∈ A, p ∈ host) ∧ (∀ p ∈ B, p ∈ host)) := by
      rintro ⟨ok,insideI,insideQ⟩
      apply good
      refine ⟨ok, ?_, ?_⟩
      · intro p hp; exact insideI p (List.mem_toFinset.mp (setA.symm ▸ hp))
      · intro p hp; exact insideQ p (List.mem_toFinset.mp (setB.symm ▸ hp))
    rw [if_neg pg] at z
    rw [leading,if_neg good,z,sub_self,abs_zero,Rat.cast_zero]
    exact div_nonneg non pos.le


/-- Every bounded-degree signed polynomial is transferred from the actual
host sampler to its host-reranked leading term, charging distinct labels once. -/
theorem signed_law {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (P : Poly) (k : ℕ) (size : bounded P k) (cap : k ≤ R n) :
    ((|(∑ i ∈ atoms E, E.population.mass i * eval (first E i) (second E i) P) -
      predicted P (leading n host E.α E.β E.H)|:ℚ):ℝ) ≤ envelope n E.H k * (cost P n:ℝ) := by
  rw [eval_mean]
  exact signed_error n P _ _ _ (fun x hx => physical_leading E law x.first x.second (size x hx) cap)

/-- The original absolute coefficient bound applies to the full geometric
probe expansion, while all terms containing an excluded host site vanish. -/
theorem signed_order {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (heavy : ThirdLayer.Site → ThirdLayer.Site → Bool)
    (P : Poly) (h : ℕ) (J : List Test) (size : bounded P h) (cap : h + 3*J.length ≤ R n)
    (lengths : ∀ t ∈ J, ((TwoAxisRoots.grid n).filter
      (fun u => u ≠ t.root ∧ aligned t.dir t.root u = true)).card ≤ n) :
    let F := fixedOrder (TwoAxisRoots.grid n) heavy P J
    ((|(∑ i ∈ atoms E, E.population.mass i * eval (first E i) (second E i) F) -
      predicted F (leading n host E.α E.β E.H)|:ℚ):ℝ) ≤
      envelope n E.H (h+3*J.length) *
        (((((h+3*J.length+2:ℕ):ℝ)^2)^J.length) * (cost P n:ℝ)) := by
  let F := fixedOrder (TwoAxisRoots.grid n) heavy P J
  have num := signed_law E law F _ (fixed_order_degree _ _ _ _ size J) cap
  have bound := fixed_order_cost n E.positive heavy P h size J lengths
  have non : 0 ≤ envelope n E.H (h+3*J.length) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  apply num.trans (mul_le_mul_of_nonneg_left _ non)
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr bound

end
end NoFourCircle.HostTransfer
