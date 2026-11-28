import NoFourOnACircleV3_1
import Mathlib.Data.List.Perm.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Convert

/-! # Timetables for the adaptive matching, revision 3.2 -/
namespace NoFourCircle.Timetable
open NibbleProcess

theorem assignment_spec (word : List ℕ) (T m : ℕ) :
    word ∈ Nibble.assignments (List.range T) m ↔ word.length=m ∧ ∀ t∈word, t<T := by
  induction m generalizing word with
  | zero => cases word <;> simp [Nibble.assignments]
  | succ m ih => cases word with
    | nil => simp [Nibble.assignments]
    | cons a w => simp [Nibble.assignments,ih]; grind

private theorem split_interval {α : Type} (xs : List (ℕ × α)) (s n : ℕ) :
    ((xs.filter (fun q=>decide (q.1=s))) ++
       xs.filter (fun q=>decide (s+1≤q.1 ∧ q.1<s+1+n))).Perm
      (xs.filter (fun q=>decide (s≤q.1 ∧ q.1<s+(n+1)))) := by
  let ys := xs.filter (fun q=>decide (s≤q.1 ∧ q.1<s+(n+1)))
  have h := List.filter_append_perm (fun q : ℕ × α=>decide (q.1=s)) ys
  dsimp [ys] at h
  rw [List.filter_filter,List.filter_filter] at h
  convert h using 1; congr 3 <;> funext q <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem flatten_pairs {α : Type} (xs : List (ℕ × α)) (s n : ℕ) :
    (buckets xs s n).flatten.Perm
      (((xs.filter (fun q=>decide (s≤q.1 ∧ q.1<s+n)))).map Prod.snd) := by
  induction n generalizing s with
  | zero => simp [buckets]
  | succ n ih =>
    have h1 := List.Perm.append_left (bucket xs s) (ih (s+1))
    have h2 := (split_interval xs s n).map Prod.snd
    rw [List.map_append] at h2
    exact h1.trans h2

theorem flatten_perm {α : Type} (word : List ℕ) (es : List α) (s T : ℕ) :
    (buckets (word.zip es) s T).flatten.Perm
      ((((word.zip es).filter (fun q=>decide (s≤q.1 ∧ q.1<s+T)))).map Prod.snd) :=
  flatten_pairs _ _ _

theorem all_perm {α : Type} (word : List ℕ) (es : List α) (T : ℕ)
    (len : word.length=es.length) (inside : ∀t∈word,t<T) :
    (buckets (word.zip es) 0 T).flatten.Perm es := by
  have h := flatten_perm word es 0 T
  have filt : (word.zip es).filter (fun q=>decide (0≤q.1 ∧ q.1<0+T))=word.zip es := by
    apply List.filter_eq_self.mpr
    intro q hq
    simp [inside _ (List.of_mem_zip hq).1]
  rwa [filt,List.map_snd_zip (by omega)] at h

/-- One factor for each currently due edge and one survival factor for
each edge whose assigned time is at or after the present round. -/
def baseline (word : List ℕ) (p Q : ℕ→ℚ) (s : ℕ) : ℕ→ℚ
  | 0 => 1
  | n+1 => (p s ^ word.countP (fun a=>decide (s=a)) *
            Q s ^ word.countP (fun a=>decide (s≤a))) * baseline word p Q (s+1) n

private theorem baseline_range (word : List ℕ) (p Q : ℕ→ℚ) (s n : ℕ) :
    baseline word p Q s n=Nibble.product ((List.range' s n).map (fun t=>
      p t ^ word.countP (fun a=>decide (t=a)) * Q t ^ word.countP (fun a=>decide (t≤a)))) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [baseline,List.range'_succ,List.map_cons,Nibble.product,ih]

theorem full_weight (word : List ℕ) (p Q : ℕ→ℚ) (T : ℕ) (inside : ∀t∈word,t<T) :
    baseline word p Q 0 T=Nibble.product (word.map (fun t=>p t*Nibble.cumulative Q (t+1))) := by
  simpa [baseline_range,List.range_eq_range'] using Nibble.timetable_weight p Q T word inside

theorem due_count {α : Type} (word : List ℕ) (es : List α) (t : ℕ) (len : word.length=es.length) :
    (bucket (word.zip es) t).length=word.countP (fun a=>decide (t=a)) := by
  have hf := List.map_fst_zip (l₁:=word) (l₂:=es) (by omega)
  conv_rhs => rw [←hf,List.countP_map,List.countP_eq_length_filter]
  unfold bucket
  simp only [List.length_map]
  congr 2
  funext q
  simp [eq_comm]

theorem surviving_count {α : Type} (word : List ℕ) (es : List α) (s n : ℕ)
    (len : word.length=es.length) (inside : ∀ t∈word,t<s+n) :
    (buckets (word.zip es) s n).flatten.length=word.countP (fun a=>decide (s≤a)) := by
  have hf := List.map_fst_zip (l₁:=word) (l₂:=es) (by omega)
  have h := (flatten_perm word es s n).length_eq
  simp only [List.length_map] at h
  rw [h]
  conv_rhs => rw [←hf,List.countP_map,List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro q hq
  simp [inside _ (List.of_mem_zip hq).1]

/-- A uniform loss d at each of T rounds contributes a relative error
bounded by B^(-51000) on both sides, including simultaneous targets. -/
theorem accumulated (B T : ℕ) (base : 2≤B) (rounds : T≤B^4) :
    let d := NibbleScale.scale B (-51010)
    let ε := NibbleScale.scale B (-51000)
    1-ε≤(1-d)^T ∧ ((1-d)⁻¹)^T≤1+ε := by
  dsimp only
  have b : (2:ℚ)≤(B:ℚ) := by exact_mod_cast base
  have bp : 0<(B:ℚ) := by linarith
  let d := NibbleScale.scale B (-51010)
  let ε := NibbleScale.scale B (-51000)
  have dpos : 0<d := by dsimp [d,NibbleScale.scale]; positivity
  have epos : 0<ε := by dsimp [ε,NibbleScale.scale]; positivity
  have hT : (T:ℚ)≤(B:ℚ)^4 := by exact_mod_cast rounds
  have powShift : (B:ℚ)^4*d*(B:ℚ)^6=ε := by
    dsimp [d,ε,NibbleScale.scale]
    rw [← zpow_natCast (B:ℚ) 4, ← zpow_natCast (B:ℚ) 6, ← zpow_add₀ bp.ne',← zpow_add₀ bp.ne']
    rfl
  have b6 : (2:ℚ)≤(B:ℚ)^6 := by
    calc (2:ℚ)≤2^6 := by norm_num
         _ ≤ (B:ℚ)^6 := pow_le_pow_left₀ (by norm_num) b 6
  have cost : 2*((T:ℚ)*d)≤ε := by
    calc _ ≤ 2*((B:ℚ)^4*d) := by gcongr
         _ ≤ _ := by rw [←powShift]; nlinarith [mul_nonneg (show 0≤(B:ℚ)^4*d by positivity) (sub_nonneg.mpr b6)]
  have d1 : d≤1 := by dsimp [d,NibbleScale.scale]; apply zpow_le_one_of_nonpos₀ (by linarith) (by decide)
  have e1 : ε≤1 := by dsimp [ε,NibbleScale.scale]; apply zpow_le_one_of_nonpos₀ (by linarith) (by decide)
  have bound := Nibble.power_survival_lower d ⟨dpos.le,d1⟩ T
  change 1-(T:ℚ)*d≤(1-d)^T at bound
  change 1-ε≤(1-d)^T ∧ ((1-d)⁻¹)^T≤1+ε
  have td : 0≤(T:ℚ)*d := by positivity
  have fpos : 0<(1-d)^T := by linarith
  rw [inv_pow,inv_le_iff_one_le_mul₀ fpos]
  refine ⟨by linarith,?_⟩
  nlinarith [mul_nonneg epos.le (sub_nonneg.mpr bound),
             mul_nonneg td (sub_nonneg.mpr e1)]
end NoFourCircle.Timetable
