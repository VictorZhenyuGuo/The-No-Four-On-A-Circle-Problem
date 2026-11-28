import NoFourOnACircleV3_2_FullPattern
/-! # The geometric contribution to the posterior rejection probability -/
namespace NoFourCircle.PaperPattern.Rejection
open JointPattern.Grid
open scoped BigOperators

theorem allowance_rate {n R : ℕ} (ds : Finset GridPoint) (I Q : Finset GridPoint) (μ : ℚ)
    (hn : 1≤n) (hr : 1≤R) (sz : ∀d∈ds,Pools.small R d) (mp : 0≤μ) (unit : (n:ℚ)*μ≤1) :
    allowance n (Pools.resources ds R n) (Pools.axes ds R n) I Q μ ≤ μ^I.card *
      ((26244*3^40:ℚ)*(R:ℚ)^6/(n:ℚ)^2
        +(2*Q.card+2*(Q.card:ℚ)^2*(2*I.card+81*(R:ℚ)^3))/(n:ℚ)) := by
  let v : ℚ := n
  let r : ℚ := R
  let i : ℚ := I.card
  let q : ℚ := Q.card
  let ps : ℚ := μ^I.card
  let nr : ℚ := (Pools.resources ds R n).card
  let na : ℚ := (Pools.axes ds R n).card
  let nq : ℚ := Q.offDiag.card
  have p0 : 0≤ps := pow_nonneg mp _
  have np : 0<v := by dsimp [v];exact_mod_cast (show 0<n by omega)
  have r0 : 0≤r := Nat.cast_nonneg _
  have q0 : 0≤q := Nat.cast_nonneg _
  have i0 : 0 ≤ i := Nat.cast_nonneg _
  have A:=Pools.geometric_counts ds hr hn sz
  have B : nr≤13122*v^2*r^6 := by dsimp only [nr,v,r];exact_mod_cast A.2
  have C : na≤81*v*r^3 := by dsimp only [na,v,r];exact_mod_cast A.1
  have Qc : Q.offDiag.card≤Q.card*Q.card :=
    (Finset.card_le_card (show Q.offDiag⊆Q ×ˢ Q from fun x hx=>Finset.mem_product.mpr
      ⟨(Finset.mem_offDiag.mp hx).1,(Finset.mem_offDiag.mp hx).2.1⟩)).trans_eq (Finset.card_product ..)
  have QC : nq≤q^2 := by dsimp [nq,q];rw [pow_two];exact_mod_cast Qc
  have mu : μ≤1/v := (le_div_iff₀ np).mpr (by linarith only [unit])
  have one : nr*(3^40*(2*ps)/v^4)≤ps*((26244*3^40:ℚ)*r^6/v^2) := by
    have m:=mul_le_mul_of_nonneg_right B (show 0≤3^40*(2*ps)/v^4 by positivity)
    refine m.trans_eq ?_
    field_simp;ring
  have two : q*(2*(ps*μ))≤ps*(2*q/v) := by
    apply (show q*(2*(ps*μ))=(ps*(2*q))*μ by ring).le.trans
    exact (mul_le_mul_of_nonneg_left mu (by positivity)).trans_eq (by ring)
  have axis : na*μ^2≤81*r^3/v := by
    refine (mul_le_mul C (pow_le_pow_left₀ mp mu 2) (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have part : 2*i*μ+na*μ^2≤(2*i+81*r^3)/v := by
    have m:=mul_le_mul_of_nonneg_left mu (show 0≤2*i by positivity)
    exact (add_le_add m axis).trans_eq (by ring)
  have sumNonneg : 0≤2*i*μ+na*μ^2 := by dsimp only [na];positivity
  have three : nq*(2*ps*(2*i*μ+na*μ^2))≤ps*(2*q^2*(2*i+81*r^3)/v) := by
    have m := mul_le_mul QC (mul_le_mul_of_nonneg_left part (show 0≤2*ps by positivity))
      (mul_nonneg (by positivity) sumNonneg) (sq_nonneg _)
    exact m.trans_eq (by ring)
  unfold allowance
  rw [pow_succ μ I.card]
  change nr*(3^40*(2*ps)/v^4)+q*(2*(ps*μ))+nq*(2*ps*(2*i*μ+na*μ^2))≤_
  refine (add_le_add (add_le_add one two) three).trans_eq ?_
  dsimp only [ps,r,v,q,i]
  ring

end NoFourCircle.PaperPattern.Rejection
