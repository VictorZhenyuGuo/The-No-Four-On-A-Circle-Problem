import NoFourOnACircleV3_2_CheckedRound
import NoFourOnACircleV3_2_Timetable

/-! # Probability of a fixed timetable in the adaptive typed matching -/
namespace NoFourCircle.CheckedRound
open NibbleProcess NibbleScale NibbleSchedule

set_option exponentiation.threshold 310000

private instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :
    Decidable (NibbleProcess.gate s b due future) := by unfold NibbleProcess.gate; infer_instance

/-- The actual sequence of kernels from a specified instant for a specified duration. -/
def tailRounds {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (i : Input G k θ D B R C) :
    (t m : ℕ) → t+m≤numberOfRounds B → List (Round G)
  | _,0,_ => []
  | t,m+1,h => windowRound i t (by omega)::tailRounds i (t+1) m (by omega)

abbrev rounds {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (i : Input G k θ D B R C) :=
  tailRounds i 0 (numberOfRounds B) (by omega)

theorem tailRounds_length {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (i : Input G k θ D B R C) (t m : ℕ) (h : t+m≤numberOfRounds B) :
    (tailRounds i t m h).length=m := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp [tailRounds,ih]

private theorem gated_average {α : Type} (tree : Draw α) (pass : α→Bool) (f : α→ℚ) (l u : ℚ)
    (h : ∀a,pass a=true → l≤f a ∧ f a≤u) :
    l*tree.expect (fun o=>indicator (pass o))≤tree.expect (fun o=>if pass o then f o else 0) ∧
    tree.expect (fun o=>if pass o then f o else 0)≤u*tree.expect (fun o=>indicator (pass o)) := by
  induction tree with
  | pure x =>
    cases hx : pass x with
    | false => simp [Draw.expect,hx,indicator]
    | true => simpa [Draw.expect,hx,indicator] using h x hx
  | flip p prop a b ia ib =>
    have L := add_le_add (mul_le_mul_of_nonneg_left ia.1 prop.1)
      (mul_le_mul_of_nonneg_left ib.1 (sub_nonneg.mpr prop.2))
    have U := add_le_add (mul_le_mul_of_nonneg_left ia.2 prop.1)
      (mul_le_mul_of_nonneg_left ib.2 (sub_nonneg.mpr prop.2))
    simp only [Draw.expect]
    exact ⟨by linarith only [L], by linarith only [U]⟩

private theorem suffix_matching {G : FiniteTypedHypergraph} (xs ys : List G.Edge)
    (h : G.IsMatching (xs++ys)) : G.IsMatching ys :=
  ⟨(List.nodup_append.mp h.1).2.1,fun e a f b ne =>
    h.2 e (List.mem_append_right _ a) f (List.mem_append_right _ b) ne⟩

theorem tail_path {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (inp : Input G k θ D B R C) (verts : G.vertexCount≤B^300003)
    (word : List ℕ) (es : List G.Edge) (len : word.length=es.length)
    (t m : ℕ) (time : t+m≤numberOfRounds B) (within : ∀ a∈word, a<t+m)
    (s : State G) (sound : Sound s) (cap : Cap k θ D B t s)
    (matchAll : G.IsMatching (buckets (word.zip es) t m).flatten)
    (live : ∀ e∈(buckets (word.zip es) t m).flatten,e∈s.live)
    (size : (buckets (word.zip es) t m).flatten.length≤B^10001) :
    let d := scale B (-51010)
    let weight := Timetable.baseline word (p G k θ D B) (Q G k θ D B) t m
    let z := pathProbability s (tailRounds inp t m time) (buckets (word.zip es) t m)
    0≤weight ∧ (1-d)^m*weight≤z ∧ z≤((1-d)⁻¹)^m*weight := by
  induction m generalizing t s with
  | zero => simp [Timetable.baseline,tailRounds,buckets,pathProbability]
  | succ m ih =>
    let pp := p G k θ D B
    let qq := Q G k θ D B
    let d := scale B (-51010)
    let due := bucket (word.zip es) t
    let plan := buckets (word.zip es) (t+1) m
    let later := plan.flatten
    let r := windowRound inp t (by omega)
    let next := tailRounds inp (t+1) m (by omega)
    let weight := pp t ^ word.countP (fun a=>decide (t=a)) * qq t ^ word.countP (fun a=>decide (t≤a))
    let rest := Timetable.baseline word pp qq (t+1) m
    let lower := (1-d)^m*rest
    let upper := ((1-d)⁻¹)^m*rest
    let check := fun x=>degreeCheck (step s x) r.nextCap && decide (NibbleProcess.gate s x due later)
    let prob := (drawChoices s r).expect (fun x=>indicator (check x))
    let val := fun x => pathProbability (step s x) next plan
    have dpos := loss_range B inp.base
    change 0<d ∧ d<1 at dpos
    have fpos : 0<1-d := by linarith
    have fneg : 0<(1-d)⁻¹ := inv_pos.mpr fpos
    change G.IsMatching (due++later) at matchAll
    change ∀e∈due++later,e∈s.live at live
    change (due++later).length≤B^10001 at size
    have len1 : due.length=word.countP (fun a=>decide (t=a)) := Timetable.due_count word es t len
    have len2 : (due++later).length=word.countP (fun a=>decide (t≤a)) :=
      Timetable.surviving_count word es t (m+1) len within
    have one := one_round inp verts t (by omega) s sound cap due later matchAll live size
    change (1-d)*(pp t^due.length*qq t^(due++later).length)≤prob ∧ prob≤(1-d)⁻¹*(pp t^due.length*qq t^(due++later).length) at one
    rw [len1,len2] at one
    change (1-d)*weight≤prob ∧ prob≤(1-d)⁻¹*weight at one
    have env := schedule_envelope (canonicalSlots G k) θ B R t D inp.base (by omega) inp.logScale
      inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
    have ppos : 0≤pp t := env.2.1.1
    have qqpos : 0≤qq t := by have h : 1≤2*qq t := env.2.2.2.2.1.1; linarith
    have wpos : 0≤weight := mul_nonneg (pow_nonneg ppos _) (pow_nonneg qqpos _)
    have rest_pos : 0≤rest := by
      have general (a j : ℕ) (time' : a+j≤numberOfRounds B) :
          0≤Timetable.baseline word pp qq a j := by
        induction j generalizing a with
        | zero => exact zero_le_one
        | succ j hj =>
          have e := schedule_envelope (canonicalSlots G k) θ B R a D inp.base (by omega) inp.logScale
            inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
          have g : 1≤2*qq a := e.2.2.2.2.1.1
          exact mul_nonneg (mul_nonneg (pow_nonneg e.2.1.1 _) (pow_nonneg (show 0≤qq a by linarith) _))
            (hj (a+1) (by omega))
      exact general (t+1) m (by omega)
    have lpos : 0≤lower := mul_nonneg (pow_nonneg fpos.le _) rest_pos
    have upos : 0≤upper := mul_nonneg (pow_nonneg fneg.le _) rest_pos
    have step_est (x) (hx : check x=true) : lower≤val x ∧ val x≤upper := by
      obtain ⟨pass,gate'⟩ := Bool.and_eq_true_iff.mp hx
      have gates : NibbleProcess.gate s x due later := of_decide_eq_true gate'
      have newCap : Cap k θ D B (t+1) (step s x) :=
        fun v => of_decide_eq_true (List.all_eq_true.mp pass v (List.mem_finRange v))
      apply (ih (t+1) (by omega) (fun a ha=>by have := within a ha; omega) (step s x)
        (step_sound s sound x) newCap (suffix_matching due later matchAll) gates.2 (by
          change later.length≤B^10001; simp only [List.length_append] at size; omega)).2
    have av := gated_average (drawChoices s r) check val lower upper step_est
    change lower*prob≤_ ∧ _≤upper*prob at av
    have lo := le_trans (mul_le_mul_of_nonneg_left one.1 lpos) av.1
    have hi := le_trans av.2 (mul_le_mul_of_nonneg_left one.2 upos)
    change 0≤weight*rest ∧ (1-d)^(m+1)*(weight*rest)≤_ ∧ _≤((1-d)⁻¹)^(m+1)*(weight*rest)
    refine ⟨mul_nonneg wpos rest_pos,?_,?_⟩
    · rw [pow_succ]
      calc _ = lower*((1-d)*weight) := by dsimp [lower];ring
           _ ≤ _ := lo
    · rw [pow_succ]
      calc _ ≤ upper*((1-d)⁻¹*weight) := hi
           _ = _ := by dsimp [upper];ring

/-- History-free timetable estimate for the matching started on the original graph. -/
theorem path_from_initial {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (inp : Input G k θ D B R C) (verts : G.vertexCount≤B^300003)
    (cap : Cap k θ D B 0 (initial G))
    (word : List ℕ) (es : List G.Edge) (len : word.length=es.length)
    (within : ∀a∈word, a<numberOfRounds B) (matchAll : G.IsMatching es) (size : es.length≤B^10001) :
    let t := numberOfRounds B
    let d := scale B (-51010)
    let W := Timetable.baseline word (p G k θ D B) (Q G k θ D B) 0 t
    let z := pathProbability (initial G) (rounds inp) (buckets (word.zip es) 0 t)
    0≤W ∧ (1-d)^t*W≤z ∧ z≤((1-d)⁻¹)^t*W := by
  have pm := Timetable.all_perm word es _ len within
  have hm : G.IsMatching (buckets (word.zip es) 0 (numberOfRounds B)).flatten :=
    ⟨pm.nodup_iff.mpr matchAll.1, fun e he f hf ne => matchAll.2 e (pm.mem_iff.mp he) f (pm.mem_iff.mp hf) ne⟩
  exact tail_path inp verts word es len 0 _ (by omega) (by simpa using within)
    (initial G) (initial_sound G) cap hm (fun e _=>List.mem_finRange e)
    (le_trans pm.length_eq.le size)

end NoFourCircle.CheckedRound
