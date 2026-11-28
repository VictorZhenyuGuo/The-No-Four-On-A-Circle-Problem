import NoFourOnACircleV3_2_OrdinaryOldSpread

/-! # Integrating optional old marks one line at a time -/
namespace NoFourCircle.ThirdLayer.ThirdSpread
open AxisVacancy TwoColourPopulation PopulationTransfer FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

structure Row where
  carrier : Finset Site
  cost : Site → ℚ

def Row.bounded (r : Row) (n : ℕ) (H : ℚ) :=
  (∀u∈r.carrier,0≤r.cost u ∧ r.cost u≤H) ∧ ∑u∈r.carrier,r.cost u≤n

def clear (n : ℕ) (A : Finset Site) (rows : List Row) :=
  nonSpecial A ∧ A⊆TwoAxisRoots.grid n ∧ ∀r∈rows,Disjoint A r.carrier

def markedNorm (n : ℕ) (prob : Finset Site→ℚ) (A : Finset Site) : List Row→ℚ
  | []=>(n:ℚ)^A.card*prob A
  | r::rs=>markedNorm n prob A rs+∑u∈r.carrier,r.cost u*markedNorm n prob (insert u A) rs/(if u∈A then 1 else (n:ℚ))

theorem marked_coarse (n : ℕ) (hn : 0<(n:ℚ)) (H C : ℚ) (hC : 100*H+4≤C) (H0 : 0≤H)
    (prob : Finset Site→ℚ) (base : ∀A : Finset Site,A.card≤20→(n:ℚ)^A.card*prob A≤C^(A.card+1))
    (A : Finset Site) (rows : List Row) (size : A.card+rows.length≤20) (bounded : ∀r∈rows,r.bounded n H) :
    markedNorm n prob A rows≤C^(A.card+2*rows.length+1):=by
  have C1 : 1≤C:=by linarith only [hC,H0]
  induction rows generalizing A with
  | nil=>simpa [markedNorm] using base A (by simpa using size)
  | cons r rs ih=>
    have hr:=bounded r (by simp)
    have tail (s) (hs:s∈rs):=bounded s (List.mem_cons_of_mem _ hs)
    let e:=A.card+2*rs.length+1
    have old : markedNorm n prob A rs≤C^e:=ih A (by simp at size;omega) tail
    have get (u : Site) (hu:u∈r.carrier) : r.cost u*markedNorm n prob (insert u A) rs/(if u∈A then 1 else (n:ℚ))≤
        (if u∈A then H*C^e else 0)+r.cost u/n*C^(e+1):=by
      have nz:=(hr.1 u hu).1
      by_cases h:u∈A
      · rw [if_pos h,if_pos h,Finset.insert_eq_of_mem h,div_one]
        exact (mul_le_mul_of_nonneg_left old nz).trans (((mul_le_mul_of_nonneg_right (hr.1 u hu).2 (pow_nonneg (zero_le_one.trans C1) _))).trans (le_add_of_nonneg_right (by positivity [C1])))
      · rw [if_neg h,if_neg h,zero_add]
        have card:=Finset.card_insert_of_notMem h
        have z:=ih (insert u A) (by simp only [List.length_cons] at size;omega) tail
        rw [card,show A.card+1+2*rs.length+1=e+1 by dsimp [e];omega] at z
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z nz) hn.le).trans_eq (by ring)
    have each:=Finset.sum_le_sum get
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.sum_div] at each
    have card : ((r.carrier.filter (fun u=>u∈A)).card:ℚ)≤20:=by
      exact_mod_cast (Finset.card_le_card (fun _ hu=>(Finset.mem_filter.mp hu).2 : r.carrier.filter (fun u=>u∈A)⊆A)).trans (by omega)
    have cost:=mul_le_mul_of_nonneg_right card (mul_nonneg H0 (pow_nonneg (zero_le_one.trans C1) e))
    have row:=mul_le_mul_of_nonneg_right ((div_le_one hn).mpr hr.2) (pow_nonneg (zero_le_one.trans C1) (e+1))
    apply (add_le_add old (each.trans (add_le_add cost row))).trans
    change C^e+(20*(H*C^e)+1*C^(e+1))≤C^(A.card+2*(rs.length+1)+1)
    rw [show A.card+2*(rs.length+1)+1=e+2 by dsimp [e];omega,pow_add,pow_succ]
    calc
      _=C^e*(1+20*H+C):=by ring
      _≤C^e*C^2:=mul_le_mul_of_nonneg_left (show 1+20*H+C≤C^2 by nlinarith only [hC,H0,sq_nonneg (C-2)]) (pow_nonneg (zero_le_one.trans C1) _)
      _=C^(e+2):=(pow_add ..).symm

/-- At each regular node only a bounded set of possible next marks is unavailable. -/
def sparse (n : ℕ) (rows : List Row) : Prop :=
  ∀r rs,(r::rs).IsSuffix rows→∀A : Finset Site,A.card+rs.length+1≤20→clear n A (r::rs)→
    (r.carrier.filter (fun u=>¬clear n (insert u A) rs)).card≤100

theorem marked_regular (n : ℕ) (hn : 0<(n:ℚ)) (H C : ℚ) (hC : 100*H+4≤C) (H0 : 0≤H)
    (prob : Finset Site→ℚ) (base : ∀A : Finset Site,A.card≤20→(n:ℚ)^A.card*prob A≤C^(A.card+1))
    (ordinary : ∀A : Finset Site,A.card≤20→nonSpecial A→(n:ℚ)^A.card*prob A≤2^(A.card+1))
    (A : Finset Site) (rows : List Row) (size : A.card+rows.length≤20) (bounded : ∀r∈rows,r.bounded n H)
    (aid : sparse n rows) (safe : clear n A rows) :
    markedNorm n prob A rows≤2^(A.card+1)*3^rows.length+C^(A.card+3*rows.length+2)/n:=by
  have C1 : 1≤C:=by linarith only [hC,H0]
  have C0:=zero_le_one.trans C1
  induction rows generalizing A with
  | nil=>
    simp only [markedNorm,List.length_nil,pow_zero,mul_one]
    exact (ordinary A (by simpa only [List.length_nil,Nat.add_zero] using size) safe.1).trans (le_add_of_nonneg_right (by positivity))
  | cons r rs ih=>
    have hr:=bounded r (by simp)
    have tail (s) (hs:s∈rs):=bounded s (List.mem_cons_of_mem _ hs)
    have small : A.card+rs.length+1≤20:=by simpa only [List.length_cons,Nat.add_assoc] using size
    have fewer : A.card+rs.length≤20:=by omega
    have aid' : sparse n rs:=fun s ss hs=>aid s ss (hs.trans (List.suffix_cons _ _))
    have cleared : clear n A rs:=⟨safe.1,safe.2.1,fun s hs=>safe.2.2 s (List.mem_cons_of_mem _ hs)⟩
    have old:=ih A fewer tail aid' cleared
    let e:=A.card+3*rs.length+2
    let main:=(2:ℚ)^(A.card+1)*3^rs.length
    let val:=2*main+C^(e+1)/n
    let bad:=r.carrier.filter (fun u=>¬clear n (insert u A) rs)
    have exceptions : bad.card≤100:=aid r rs (by rfl) A small safe
    have value (u : Site) (hu:u∈r.carrier) :
        r.cost u*markedNorm n prob (insert u A) rs/(if u∈A then 1 else (n:ℚ))≤
          r.cost u/n*val+(if u∈bad then H/n*C^(e+1) else 0):=by
      have nz:=(hr.1 u hu).1
      have fresh : u∉A:=fun h=>Finset.disjoint_left.mp (safe.2.2 r (by simp)) h hu
      have card:=Finset.card_insert_of_notMem fresh
      have nr : (insert u A).card+rs.length≤20:=by omega
      rw [if_neg fresh,show r.cost u*markedNorm n prob (insert u A) rs/(n:ℚ)=r.cost u/n*markedNorm n prob (insert u A) rs by ring]
      have val0 : 0≤val:=by dsimp [val,main];positivity
      by_cases good : clear n (insert u A) rs
      · rw [if_neg (show u∉bad from fun z=>((Finset.mem_filter.mp z).2 good)),add_zero]
        apply mul_le_mul_of_nonneg_left _ (div_nonneg nz hn.le)
        apply (ih _ nr tail aid' good).trans_eq
        dsimp [val,main,e]
        rw [card,show A.card+1+3*rs.length+2=A.card+3*rs.length+2+1 by omega,pow_succ (2:ℚ) (A.card+1)];ring
      · rw [if_pos (show u∈bad from Finset.mem_filter.mpr ⟨hu,good⟩)]
        have coarse:=marked_coarse n hn H C hC H0 prob base (insert u A) rs nr tail
        have maxc:=coarse.trans (pow_le_pow_right₀ C1 (show (insert u A).card+2*rs.length+1≤e+1 by dsimp [e];omega))
        apply (mul_le_mul_of_nonneg_left maxc (div_nonneg nz hn.le)).trans
        exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hr.1 u hu).2 hn.le) (pow_nonneg C0 _))).trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg nz hn.le) val0))
    have each:=Finset.sum_le_sum value
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_div,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at each
    have card : ((r.carrier.filter (fun u=>u∈bad)).card:ℚ)≤100:=by
      exact_mod_cast (Finset.card_le_card (fun _ hu=>(Finset.mem_filter.mp hu).2 : r.carrier.filter (fun u=>u∈bad)⊆bad)).trans exceptions
    have val0 : 0≤val:=by dsimp [val,main];positivity
    have row:=mul_le_mul_of_nonneg_right ((div_le_one hn).mpr hr.2) val0
    have worst:=mul_le_mul_of_nonneg_right card (mul_nonneg (div_nonneg H0 hn.le) (pow_nonneg C0 (e+1)))
    apply (add_le_add old (each.trans (add_le_add row worst))).trans
    change main+C^e/n+(1*val+100*(H/n*C^(e+1)))≤2^(A.card+1)*3^(rs.length+1)+C^(A.card+3*(rs.length+1)+2)/n
    rw [show A.card+3*(rs.length+1)+2=e+3 by dsimp [e];omega,pow_succ (3:ℚ) rs.length]
    dsimp only [val,main]
    have num : C^e+C^(e+1)+100*H*C^(e+1)≤C^(e+3):=by
      rw [pow_succ C e,pow_add]
      calc
        _=C^e*(1+C+100*H*C):=by ring
        _≤C^e*C^3:=mul_le_mul_of_nonneg_left (show 1+C+100*H*C≤C^3 by
          have h:=mul_le_mul_of_nonneg_right hC C0
          have t:=pow_le_pow_right₀ C1 (show 2≤3 by decide)
          nlinarith only [h,t,C1]) (pow_nonneg C0 _)
        _=C^(e+3):=(pow_add ..).symm
    have rest:=div_le_div_of_nonneg_right num hn.le
    have id : C^e/n+(C^(e+1)/n+100*(H/n*C^(e+1)))=(C^e+C^(e+1)+100*H*C^(e+1))/n:=by ring
    linarith only [rest,id]


end
end NoFourCircle.ThirdLayer.ThirdSpread
