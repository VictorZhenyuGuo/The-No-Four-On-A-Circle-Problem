import NoFourOnACircleV3_2_ProjectionCells

/-! # The aggregate cyclic spectrum bounds every physical square label -/
namespace NoFourCircle.SpecialProjection
open CyclicProjection SpecialRanks RootTestGeometry JointPattern.Grid PaperPattern.Rejection
open AxisAssignments AxisAssignments.AllLine ThirdLayer.SquareReference TwoColourPopulation
open scoped BigOperators
noncomputable section

private theorem keys_nd (n : ℕ) (e : Key) : (lineKeys n e).Nodup := by
  have elim (b : Bool) : Function.Injective (fun i:ℕ=>(b,i)) := fun _ _ h=>congrArg Prod.snd h
  cases e <;> simp [lineKeys,diag,List.Nodup.map (elim _) List.nodup_range,List.nodup_append,Function.Injective]

private theorem nonneg {a b H : ℚ} (n N : ℕ) (np : 0<n) (nN : N≤n) (hh : 2<H) (a0:0≤a) (_a1:a≤1) (b0:0≤b) (b1:b≤1)
    (drop : Bool) (i j : ℕ) (hi:i<N) (hj:j<N) : 0≤rankWeight n a b H drop N i j := by
  have np':(0:ℚ)<n:=by exact_mod_cast np
  let l:=halfBand N H
  have k (v w:ℕ) (vn:v<N) (wn:w<N):0≤Kline N l ((v:ℤ)-w):=(kernel_range (by omega) hh vn wn).1
  have ab:=mul_nonneg a0 b0
  have comp:=mul_le_of_le_one_right ab ((div_le_one np').mpr (by exact_mod_cast nN) : (N:ℚ)/n≤1)
  have ab1:=mul_le_of_le_one_right a0 b1
  cases drop with
  | true=>exact k i j hi hj
  | false=>apply add_nonneg (mul_nonneg (by linarith only [comp,ab1,b0]) (k i j hi hj))
           apply mul_nonneg (mul_nonneg ab (by positivity))
           apply div_nonneg (Finset.sum_nonneg (fun v hv=>mul_nonneg (k i v hi (Finset.mem_range.mp hv)) (k v j (Finset.mem_range.mp hv) hj))) (by positivity)

theorem fiber_bound {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1) (e : Key) (s : ℕ) (drop : Bool)
    (Y : Finset RootPair) (ok : ∀z∈Y,z.1∈squarePoints n ∧ z.2∈lineSites n (dir e) z.1 ∧
       Pools.polar (dir e) z.1 z.2=label n e s ∧ (drop=false ∨ z.1≠z.2)) :
    (∑z∈Y,if drop then gridKernel n E.H z.1 (dir e) z.2 else partnerDensity E (dir e) z.1 z.2)≤
     ((CyclicProjection.spectrum n (diag e)).map (mass n E.α E.β E.H drop s)).sum := by
  let V := (lineKeys n e).toFinset.sigma (fun k=>Finset.range (size n e k))
  let f (z:RootPair):Σ _k:Bool×ℕ,ℕ:=⟨address n e z.1,rankOn n e z.1⟩
  let t (k:Bool×ℕ):=(s:ℤ)-((n-size n e k:ℕ):ℤ)
  let C (v:Σ _k:Bool×ℕ,ℕ) := 0≤t v.1-v.2 ∧ t v.1-v.2<(size n e v.1:ℤ) ∧ (drop=false ∨ (v.2:ℤ)≠t v.1-v.2)
  let F (v:Σ _k:Bool×ℕ,ℕ) : ℚ := if C v then rankWeight n E.α E.β E.H drop (size n e v.1) v.2 (t v.1-v.2) else 0
  have on {z} (hz:z∈Y) :=ok z hz
  have board {z} (hz:z∈Y) :=(List.mem_filter.mp (on hz).2.1).1
  have along {z} (hz:z∈Y):parallel (dir e) z.1 z.2 :=of_decide_eq_true (List.mem_filter.mp (on hz).2.1).2
  have ad {z} (hz:z∈Y):address n e z.1=address n e z.2:=addr_eq n e (along hz)
  have ix (p : GridPoint) (hp : p∈squarePoints n) : rankOn n e p<size n e (address n e p) := by
    have pp : p∈lineSites n (dir e) p :=List.mem_filter.mpr ⟨hp,by simp [parallel]⟩
    rw [←coord_size n e hp,←coord_rank n e hp pp];exact List.idxOf_lt_length_of_mem pp
  have rk {z} (hz:z∈Y) : t (f z).1-(rankOn n e z.1:ℤ)=(rankOn n e z.2:ℤ) :=by
    have he:=(rank_polar n e (on hz).1 (board hz) (along hz) s).mp (on hz).2.2.1;change (s:ℤ)-_ - _=_;linarith only [he]
  have pos {z} (hz:z∈Y):C (f z) := by
    change 0≤t (f z).1-(rankOn n e z.1:ℤ) ∧ _ ∧ _
    dsimp only [C,f]
    have rki:=rk hz;dsimp only [f] at rki;rw [rki,ad hz]
    refine ⟨by positivity,by exact_mod_cast ix _ (board hz),?_⟩
    exact (on hz).2.2.2.imp_right (fun ne eq=>ne (addr_inj n e (on hz).1 (board hz) (ad hz) (by exact_mod_cast eq)))
  have inj : Set.InjOn f (Y:Set RootPair) :=by
    intro z hz y hy h
    have ka:address n e z.1=address n e y.1:=congrArg Sigma.fst h
    have ri:rankOn n e z.1=rankOn n e y.1:=congrArg (fun v : Σ _k:Bool×ℕ,ℕ=>v.2) h
    apply Prod.ext (addr_inj n e (on hz).1 (on hy).1 ka ri)
    apply addr_inj n e (board hz) (board hy) ((ad hz).symm.trans (ka.trans (ad hy)))
    apply Int.ofNat_inj.mp;rw [←rk hz,←rk hy,h,ri]
  have sub : Y.image f⊆V :=by
    intro v hv;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr (addr_mem n e (on hz).1),Finset.mem_range.mpr (ix _ (on hz).1)⟩
  have weights (z) (hz:z∈Y) : (if drop then gridKernel n E.H z.1 (dir e) z.2 else partnerDensity E (dir e) z.1 z.2)=F (f z) :=by
    rw [physical_weight E e drop (on hz).1 (on hz).2.1];unfold F;rw [if_pos (pos hz)];change _=rankWeight _ _ _ _ _ _ _ (t (f z).1-(rankOn n e z.1:ℤ));rw [rk hz]
  have bound (k) (hk:k∈(lineKeys n e).toFinset) : size n e k≤n :=by
    have mem:=List.mem_toFinset.mp hk
    cases e <;> simp [size,lineKeys,diag] at mem ⊢ <;> rcases mem with ⟨a,ha,rfl⟩|rfl|⟨a,ha,rfl⟩ <;> simp <;> omega
  rw [Finset.sum_congr rfl weights,←Finset.sum_image inj]
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun v hv _=>show 0≤F v by
    unfold F;split
    next good=>
      have j: ((t v.1-v.2).toNat:ℤ)=t v.1-v.2:=Int.toNat_of_nonneg good.1
      rw [←j];exact nonneg n _ E.positive (bound _ (Finset.mem_sigma.mp hv).1) E.width α.1 α.2 β.1 β.2 drop _ _ (Finset.mem_range.mp (Finset.mem_sigma.mp hv).2) (by have lim:=good.2.1;omega)
    next =>exact le_rfl)).trans_eq
  rw [Finset.sum_sigma]
  change (∑k∈(lineKeys n e).toFinset, slice _ (t k) _ (rankWeight n E.α E.β E.H drop _))=_
  simp_rw [show ∀k,slice (size n e k) (t k) drop (rankWeight n E.α E.β E.H drop (size n e k))=mass n E.α E.β E.H drop s (size n e k) from fun k=>rank_slice n E.α E.β E.H E.width drop s (size n e k)]
  rw [List.sum_toFinset _ (keys_nd n e),←spectrum,List.map_map];rfl

end
end NoFourCircle.SpecialProjection
