import NoFourOnACircleV3_2_SquareDenominator
import Mathlib.Tactic.LinearCombination

/-! # Literal ordinary-axis constants from Lemma 4.2 -/
namespace NoFourCircle.PaperOrdinaryBounds
open RootTestGeometry AxisAssignments FirstLineGraph ReflectionCount
open ThirdLayer ThirdLayer.SquareReference TwoColourPopulation FirstDirections FirstSource
open PaperScale JointPattern.Grid SecondGeometry SecondGraph RowConditional ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024
set_option maxRecDepth 2000

private theorem reflected_candidate {d c u p} (prim : Int.gcd d.x d.y=1)
    (h : Reflected d c u p) (px : 0≤p.x) (py : 0≤p.y) :
    OrdinaryAxis.candidate d.x d.y c p.x.toNat p.y.toNat := by
  obtain ⟨s,t,bez⟩:=LightTrapezoid.coprime_bezout prim
  obtain ⟨line,eqn⟩:=h
  let x:=u.x-p.x
  let y:=u.y-p.y
  have det : d.x*y=d.y*x := by dsimp [x,y];unfold parallel at line;linarith
  have hx : x=d.x*(s*x+t*y) := by linear_combination -x*bez-t*det
  have hy : y=d.y*(s*x+t*y) := by linear_combination -y*bez+s*det
  refine ⟨s*x+t*y,?_⟩
  simp only [OrdinaryAxis.normSq,Int.toNat_of_nonneg px,Int.toNat_of_nonneg py]
  change u.x-p.x=_ at hx
  change u.y-p.y=_ at hy
  linear_combination -eqn+d.x*hx+d.y*hy

private theorem same_bin {x y m : ℕ} (e : x/m=y/m) (d : (m:ℤ)∣(y:ℤ)-(x:ℤ)) : x=y := by
  have h : (x:ℤ)%(m:ℤ)=(y:ℤ)%(m:ℤ) := Int.modEq_iff_dvd.mpr d
  rw [←Int.natCast_emod,←Int.natCast_emod] at h
  have r:=Int.ofNat_inj.mp h
  have z:=Nat.mod_add_div x m
  rw [e,r,Nat.mod_add_div] at z
  exact z.symm

theorem pair_count (n : ℕ) (d : GridPoint) (c : ℤ) (prim : Int.gcd d.x d.y=1) :
    (pairs n d c).length≤n*((n-1)/OrdinaryAxis.index d.x d.y+1) := by
  let L:=(pairs n d c).toFinset
  let enc:=fun a : RootPair=>(a.1.y.toNat,a.1.x.toNat/OrdinaryAxis.index d.x d.y)
  have nz : d.x≠0 ∨ d.y≠0 := by by_contra! h;simp [h.1,h.2] at prim
  have rect {p : GridPoint} (hp : p∈squarePoints n) := (mem_rectanglePoints_iff.mp hp)
  have sw {u p} (h : Reflected d c u p) : Reflected d c p u := by
    obtain ⟨l,b⟩:=h
    exact ⟨by unfold parallel at *;linarith,by linarith⟩
  have inj : Set.InjOn enc (L:Set RootPair) := by
    intro a ha b hb eqn
    obtain ⟨ab,_,_,ar⟩:=pair_mem (List.mem_toFinset.mp ha)
    obtain ⟨bb,_,_,br⟩:=pair_mem (List.mem_toFinset.mp hb)
    obtain ⟨a0,_,ay,_⟩:=rect ab
    obtain ⟨b0,_,by0,_⟩:=rect bb
    have ey:=congrArg Prod.fst eqn
    change a.1.y.toNat=b.1.y.toNat at ey
    have ca:=reflected_candidate prim ar a0 ay
    have cb:=reflected_candidate prim br b0 by0
    rw [←ey] at cb
    have divs:=OrdinaryAxis.same_row_congruence prim ca cb
    have bin:=same_bin (congrArg Prod.snd eqn) divs
    have equal : a.1=b.1 := by
      have xeq : a.1.x=b.1.x := by omega
      have yeq : a.1.y=b.1.y := by omega
      exact (show ∀ p q : GridPoint,p.x=q.x → p.y=q.y → p=q by rintro ⟨x,y⟩ ⟨z,w⟩ rfl rfl;rfl) _ _ xeq yeq
    exact Prod.ext equal (reflection_unique nz (equal ▸ sw ar) (sw br))
  have map : Set.MapsTo enc (L:Set RootPair)
      (↑(Finset.range n ×ˢ Finset.range ((n-1)/OrdinaryAxis.index d.x d.y+1))) := by
    intro a ha
    have h:=(rect (pair_mem (List.mem_toFinset.mp ha)).1)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp [enc];omega),Finset.mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  simpa only [L,List.toFinset_card_of_nodup (ReflectionCount.nodup n d c),Finset.card_product,Finset.card_range] using
    (Finset.card_le_card_of_injOn enc map inj)

theorem pair_density (n : ℕ) (d : GridPoint) (c : ℤ) (np : 0<n)
    (prim : Int.gcd d.x d.y=1) (ordinary : 2≤LightTrapezoid.height d.x d.y) :
    ((pairs n d c).length:ℚ)/(n:ℚ)^2≤1/(OrdinaryAxis.index d.x d.y:ℚ)+1/n := by
  let v:=OrdinaryAxis.index d.x d.y
  have vp : 0<v := lt_of_lt_of_le (by decide) (OrdinaryAxis.index_at_least_five _ _ prim ordinary)
  have h:=Nat.mul_le_mul_right v (pair_count n d c prim)
  have q : (n-1)/v*v≤n := (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  have h' : (pairs n d c).length*v≤n*(n+v) := by
    calc _≤(n*((n-1)/v+1))*v:=h
         _=n*((n-1)/v*v+v):=by ring
         _≤n*(n+v):=Nat.mul_le_mul_left _ (Nat.add_le_add_right q _)
  have nn : (0:ℚ)<n:=by exact_mod_cast np
  have vv : (0:ℚ)<v:=by exact_mod_cast vp
  apply (div_le_iff₀ (sq_pos_of_pos nn)).mpr
  apply (mul_le_mul_iff_right₀ vv).mp
  have cast : ((pairs n d c).length:ℚ)*v≤(n:ℚ)*(n+v):=by exact_mod_cast h'
  convert cast using 1 <;> dsimp [v] at * <;> field_simp


theorem index_two {a b : ℤ} (prim : Int.gcd a b=1)
    (ht : LightTrapezoid.height a b=2) : OrdinaryAxis.index a b=5 := by
  have ha : a.natAbs≤2 := by unfold LightTrapezoid.height at ht;omega
  have hb : b.natAbs≤2 := by unfold LightTrapezoid.height at ht;omega
  have va : a.natAbs=0 ∨ a.natAbs=1 ∨ a.natAbs=2 := by omega
  have vb : b.natAbs=0 ∨ b.natAbs=1 ∨ b.natAbs=2 := by omega
  have norm : OrdinaryAxis.normSq a b=5 := by
    unfold OrdinaryAxis.normSq
    rw [←Int.natAbs_mul_self (a:=a),←Int.natAbs_mul_self (a:=b)]
    change a.natAbs.gcd b.natAbs=1 at prim
    unfold LightTrapezoid.height at ht
    rcases va with ha|ha|ha <;> rcases vb with hb|hb|hb <;>
      simp only [ha,hb] at prim ht ⊢ <;> first | decide | exact absurd prim (by decide) | exact absurd ht (by decide)
  simp [OrdinaryAxis.index,norm]

private theorem ordinary_height {r : ℕ} {d : Direction} (mem : d∈inventory r)
    (hs : special d=false) : 2≤height d := by
  obtain ⟨_,forwardD,_⟩:=Finset.mem_filter.mp (Finset.mem_toList.mp mem)
  have nz : 0<height d := by
    by_contra! bad
    have a : d.1=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    have b : d.2=0:=Int.natAbs_eq_zero.mp (by unfold height at bad;omega)
    simp [FirstDirections.forward,a,b] at forwardD
  have one : height d≠1:=of_decide_eq_false hs
  omega

theorem actual_pair_density {c n} (E : Construction c n) (i : SecondGraph.Dir (R n))
    (s : ℤ) (ordinary : special (direction (R n) i)=false) :
    (model E).pairDensity (commonAxis i s)≤1/(OrdinaryAxis.index (direction (R n) i).1 (direction (R n) i).2:ℚ)+1/n := by
  rw [pair_density_exact]
  apply pair_density n _ s E.positive (Finset.mem_filter.mp (direction_mem (R n) i)).2.2
  exact ordinary_height (List.get_mem ..) ordinary

theorem ordinary_density {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (mem : d∈inventory (R n)) (ordinary : special d=false) :
    ordinaryDensity (model E) d p≤(1/(OrdinaryAxis.index d.1 d.2:ℚ)+1/n)/(height d:ℚ) := by
  let L:=prunedLine n d p
  let v (u : ThirdLayer.Site):=(model E).pairDensity (ProbeGraph.axisOf p u)
  let M:ℚ:=1/(OrdinaryAxis.index d.1 d.2:ℚ)+1/n
  let h:ℚ:=height d
  have h2 : 2≤h := by dsimp [h];exact_mod_cast ordinary_height mem ordinary
  have h0 : 0<h := by linarith only [h2]
  have n0 : 0<(n:ℚ):=by exact_mod_cast E.positive
  have hm : 0≤M:=by dsimp [M];positivity
  have one (u) (hu : u∈L) : v u≤M := by
    obtain ⟨inside,ne⟩:=List.mem_filter.mp hu
    obtain ⟨inGrid,along⟩:=List.mem_filter.mp inside
    obtain ⟨i,s,eq,ax⟩:=axis_along d p u mem hp (Finset.mem_toList.mp inGrid) (of_decide_eq_true ne).symm along
    dsimp only [v,M]
    rw [ax,←eq]
    exact actual_pair_density E i s (eq ▸ordinary)
  have cap (xs : List ThirdLayer.Site) (inc : ∀x∈xs,x∈L) :
      FractionalClipping.total xs v≤(xs.length:ℚ)*M := by
    induction xs with
    | nil => simp [FractionalClipping.total]
    | cons u xs ih =>
      have br:=ih (fun t ht=>inc t (List.mem_cons_of_mem u ht))
      have ur:=one u (inc u List.mem_cons_self)
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at br ⊢
      exact (add_le_add ur br).trans_eq (by ring)
  have cut:=cap L (fun _ hm=>hm)
  have geo : (L.length:ℚ)*h≤n := by
    dsimp only [L,h];exact_mod_cast pruned_length d p hp (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2
  change FractionalClipping.total L v/(n:ℚ)≤M/h
  apply (div_le_div_iff₀ n0 h0).mpr
  have aux:=mul_le_mul_of_nonneg_right cut h0.le
  have b:=mul_le_mul_of_nonneg_right geo hm
  linarith only [aux,b]


theorem ordinary_density_two {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (mem : d∈inventory (R n)) (ht : height d=2) :
    ordinaryDensity (model E) d p≤1/10+1/(2*(n:ℚ)) := by
  have sp : special d=false := by simp [special,height] at ht ⊢;omega
  have ix:=index_two (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2 ht
  have bound:=ordinary_density E p d hp mem sp
  rw [ix,ht] at bound
  convert bound using 1
  push_cast
  ring

theorem ordinary_density_large {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (mem : d∈inventory (R n)) (ht : 3≤height d) :
    ordinaryDensity (model E) d p≤2/(height d:ℚ)^3+1/(n:ℚ) := by
  have sp : special d=false := by simp [special,height] at ht ⊢;omega
  have vi:=OrdinaryAxis.index_height d.1 d.2
  have vp:=OrdinaryAxis.index_at_least_five d.1 d.2
    (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2 (by change 2≤height d;omega)
  have hh : (0:ℚ)<height d:=by exact_mod_cast (show 0<height d by omega)
  have vv : (0:ℚ)<OrdinaryAxis.index d.1 d.2:=by exact_mod_cast (show 0<OrdinaryAxis.index d.1 d.2 by omega)
  have vi' : (height d)^2≤2*OrdinaryAxis.index d.1 d.2:=vi
  have nc : (height d:ℚ)^2≤2*(OrdinaryAxis.index d.1 d.2:ℚ):=by exact_mod_cast vi'
  have inv : 1/(OrdinaryAxis.index d.1 d.2:ℚ)≤2/(height d:ℚ)^2:=by
    apply (div_le_div_iff₀ vv (sq_pos_of_pos hh)).mpr
    simpa using nc
  have h1 : (1:ℚ)≤height d:=by exact_mod_cast (show 1≤height d by omega)
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have reduce : 1/((n:ℚ)*(height d:ℚ))≤1/(n:ℚ):=by
    apply one_div_le_one_div_of_le nn
    simpa using mul_le_mul_of_nonneg_left h1 nn.le
  calc
    _≤(1/(OrdinaryAxis.index d.1 d.2:ℚ)+1/n)/(height d:ℚ):=ordinary_density E p d hp mem sp
    _≤(2/(height d:ℚ)^2+1/n)/(height d:ℚ):=div_le_div_of_nonneg_right (by linarith only [inv] : 1/(OrdinaryAxis.index d.1 d.2:ℚ)+1/n≤2/(height d:ℚ)^2+1/n) hh.le
    _=2/(height d:ℚ)^3+1/((n:ℚ)*(height d:ℚ)):=by ring
    _≤_:=by linarith only [reduce]

theorem ordinary_density_tenth {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (mem : d∈inventory (R n)) (ordinary : special d=false) :
    ordinaryDensity (model E) d p≤1/10+1/(n:ℚ) := by
  have ht:=ordinary_height mem ordinary
  rcases eq_or_lt_of_le ht with eq|gt
  · have b:=ordinary_density_two E p d hp mem eq.symm
    have h : 1/(2*(n:ℚ))≤1/(n:ℚ):=by
      apply one_div_le_one_div_of_le (by exact_mod_cast E.positive : (0:ℚ)<n)
      linarith only [Nat.cast_nonneg (α:=ℚ) n]
    linarith only [b,h]
  · have h3 : (3:ℚ)≤height d:=by exact_mod_cast (show 3≤height d by omega)
    have hpw : (27:ℚ)≤(height d:ℚ)^3:=by simpa using pow_le_pow_left₀ (by norm_num : (0:ℚ)≤3) h3 3
    have less : 2/(height d:ℚ)^3≤1/10:=by
      apply (div_le_iff₀ (by positivity : (0:ℚ)<(height d:ℚ)^3)).mpr
      linarith only [hpw]
    have bound:=ordinary_density_large E p d hp mem (by omega)
    linarith only [bound,less]

theorem ordinary_factors {c n} (E : Construction c n) (p d : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (mem : d∈inventory (R n)) (ordinary : special d=false)
    (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) :
    9/10-1/(n:ℚ)≤1-E.α^2*E.β*ordinaryDensity (model E) d p ∧
    9/10-1/(n:ℚ)≤1-E.α*E.β^2*ordinaryDensity (model E) d p := by
  have den:=ordinary_density_tenth E p d hp mem ordinary
  have pos:=(local_ordinary E p d hp mem ordinary).1
  have f1 : E.α^2*E.β≤1 := by
    simpa using mul_le_mul (pow_le_pow_left₀ a.1 a.2 2) b.2 b.1 (by norm_num : (0:ℚ)≤1^2)
  have s1 : E.α*E.β^2≤1 := by
    simpa using mul_le_mul a.2 (pow_le_pow_left₀ b.1 b.2 2) (sq_nonneg E.β) (by norm_num : (0:ℚ)≤1)
  have f:=mul_le_mul_of_nonneg_right f1 pos
  have s:=mul_le_mul_of_nonneg_right s1 pos
  constructor <;> linarith only [den,f,s]


/-- The parity definition of the index is exactly the paper's norm/gcd formula. -/
theorem index_eq (a b : ℤ) :
    OrdinaryAxis.index a b=(a.natAbs^2+b.natAbs^2)/Nat.gcd 2 (a.natAbs^2+b.natAbs^2) := by
  let N:=a.natAbs^2+b.natAbs^2
  have norm : OrdinaryAxis.normSq a b=(N:ℤ) := by
    dsimp [OrdinaryAxis.normSq,N]
    rw [←Int.natAbs_mul_self (a:=a),←Int.natAbs_mul_self (a:=b)]
    simp [pow_two]
  change OrdinaryAxis.index a b=N/Nat.gcd 2 N
  unfold OrdinaryAxis.index
  rw [norm]
  dsimp only
  have castmod : (N:ℤ)%2=((N%2:ℕ):ℤ):=by exact_mod_cast (Int.natCast_emod N 2).symm
  rw [castmod]
  by_cases even : N%2=0
  · have gcd : Nat.gcd 2 N=2 := by rw [Nat.gcd_rec,even];simp
    simp only [even,Int.natCast_zero,ite_true,gcd]
    have e:=Int.natCast_ediv N 2
    norm_num only [Nat.cast_ofNat] at e
    simpa only [Int.toNat_natCast] using (congrArg Int.toNat e).symm
  · have odd : N%2=1 := by have h:=Nat.mod_lt N (by decide : 0<2);omega
    have gcd : Nat.gcd 2 N=1 := by rw [Nat.gcd_rec,odd];simp
    simp [odd,gcd]

theorem pair_density_height (n : ℕ) (d : GridPoint) (c : ℤ) (np : 0<n)
    (prim : Int.gcd d.x d.y=1) (ordinary : 2≤LightTrapezoid.height d.x d.y) :
    ((pairs n d c).length:ℚ)/(n:ℚ)^2≤2/(LightTrapezoid.height d.x d.y:ℚ)^2+1/n := by
  have vp:=OrdinaryAxis.index_at_least_five _ _ prim ordinary
  have hp : (0:ℚ)<LightTrapezoid.height d.x d.y:=by exact_mod_cast (show 0<LightTrapezoid.height d.x d.y by omega)
  have vv : (0:ℚ)<OrdinaryAxis.index d.x d.y:=by exact_mod_cast (show 0<OrdinaryAxis.index d.x d.y by omega)
  have vi:=OrdinaryAxis.index_height d.x d.y
  have cast : (LightTrapezoid.height d.x d.y:ℚ)^2≤2*(OrdinaryAxis.index d.x d.y:ℚ):=by exact_mod_cast vi
  have inv : 1/(OrdinaryAxis.index d.x d.y:ℚ)≤2/(LightTrapezoid.height d.x d.y:ℚ)^2:=by
    apply (div_le_div_iff₀ vv (sq_pos_of_pos hp)).mpr
    simpa using cast
  have pair:=pair_density n d c np prim ordinary
  linarith only [inv,pair]

/-- The actual product denominator is uniformly bounded away from zero. -/
theorem denominator_inverse {c n} (E : Construction c n) (p : ThirdLayer.Site)
    (hp : p∈ThirdLayer.TwoAxisRoots.grid n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) :
    0<(model E).G p ∧ ((model E).G p)⁻¹≤(2:ℚ)^512 := by
  have bounds:=ordinary_denominator_lower (model E) p 64 a b
    (fun d hd hs=>⟨(local_ordinary E p d hp hd hs).1,(local_ordinary E p d hp hd hs).2.1⟩)
    (ordinary_sum E p hp)
  have main : 1≤(model E).G p*(2:ℚ)^512:=bounds.1
  have gp : 0<(model E).G p := by
    apply pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one main)
    exact (pow_pos (by norm_num : (0:ℚ)<2) 512).le
  refine ⟨gp,?_⟩
  rw [inv_eq_one_div]
  apply (div_le_iff₀ gp).mpr
  simpa only [mul_comm] using main

end
end NoFourCircle.PaperOrdinaryBounds
