import NoFourOnACircleV3_2_DiameterCounting
import NoFourOnACircleV3_2_SortedLine

/-! # A sharp upper bound using only collinearity and isosceles trapezoids -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private def rowAt (S:Finset Site) (y:ℕ):=S.filter (fun p=>p.2=(y:ℤ))
private def rowChords (n:ℕ) (S:Finset Site):=(Finset.range n).sigma (fun y=>(rowAt S y).powersetCard 2)
private def rowSum (P:Σ _y:ℕ, Finset Site):ℤ:=∑p∈P.2,p.1

private theorem row_ends {n S} (z:Σ _y:ℕ, Finset Site) (hz:z∈rowChords n S):
    ∃a b:ℤ,a<b ∧ (a,(z.1:ℤ))∈S ∧ (b,(z.1:ℤ))∈S ∧
      z.2={(a,(z.1:ℤ)),(b,(z.1:ℤ))} ∧ rowSum z=a+b:=by
  obtain ⟨sub,size⟩:=Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hz).2
  obtain ⟨p,q,pq,eq⟩:=Finset.card_eq_two.mp size
  have P:=Finset.mem_filter.mp (sub (show p∈z.2 by simp [eq]))
  have Q:=Finset.mem_filter.mp (sub (show q∈z.2 by simp [eq]))
  have pp:p=(p.1,(z.1:ℤ)):=Prod.ext rfl P.2;have qq:q=(q.1,(z.1:ℤ)):=Prod.ext rfl Q.2
  have diff:p.1≠q.1:=fun h=>pq (Prod.ext h (P.2.trans Q.2.symm))
  have sum:rowSum z=p.1+q.1:=by unfold rowSum;rw [eq];simp [pq]
  rcases lt_or_gt_of_ne diff with less|more
  · exact ⟨p.1,q.1,less,pp ▸P.1,qq ▸Q.1,eq.trans (congrArg₂ (fun a b:Site=>({a,b}:Finset Site)) pp qq),sum⟩
  · exact ⟨q.1,p.1,more,qq ▸Q.1,pp ▸P.1,eq.trans ((Finset.pair_comm p q).trans (congrArg₂ (fun a b:Site=>({a,b}:Finset Site)) qq pp)),sum.trans (add_comm ..)⟩

private theorem row_cap {n S} (ok:∀Z⊆S,Z.card=4→¬(straight Z∨hasBases n Z)) (y:ℕ):(rowAt S y).card≤3:=by
  by_contra! big;obtain ⟨Z,sub,four⟩:=Finset.exists_subset_card_eq big
  have st:straight Z:=⟨0,1,y,Or.inr one_ne_zero,fun p hp=>by simpa only [zero_mul,one_mul,zero_add] using (Finset.mem_filter.mp (sub hp)).2⟩
  exact ok Z (sub.trans (Finset.filter_subset ..)) four (Or.inl st)

private theorem inject_sums {n S} (box:S⊆grid n) (ok:∀Z⊆S,Z.card=4→¬(straight Z∨hasBases n Z)) :
    Set.InjOn rowSum (rowChords n S : Set (Σ _y:ℕ,Finset Site)):=by
  intro A hA B hB equal
  obtain ⟨a,b,ab,ha,hb,pa,sa⟩:=row_ends A hA
  obtain ⟨c,d,cd,hc,hd,pb,sb⟩:=row_ends B hB
  have sums:a+b=c+d:=sa.symm.trans (equal.trans sb)
  let y:ℤ:=A.1;let z:ℤ:=B.1
  let w:LightTrapezoid.Site×LightTrapezoid.Shape:=⟨(a,y),⟨(b,y),(c,z),(d,z)⟩⟩
  let Z:=shapeKey w
  have contained:Z⊆S:=by
    intro p h;change p∈({(a,y),(b,y),(c,z),(d,z)}:Finset Site) at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  by_cases same:y=z
  · have id:A.1=B.1:=Int.ofNat_inj.mp same
    by_cases hit:a=c
    · have e:b=d:=by omega
      exact Sigma.ext id (heq_of_eq (by rw [pa,pb,id,hit,e]))
    · have ac:a≠c:=hit
      have ad:a≠d:=by omega
      have bc:b≠c:=by omega
      have bd:b≠d:=by omega
      have four:Z.card=4:=Finset.card_eq_four.mpr ⟨(a,y),(b,y),(c,z),(d,z),by simp [ab.ne],by simp [ac],by simp [ad],by simp [bc],by simp [bd],by simp [cd.ne],rfl⟩
      exfalso;apply ok Z contained four;left
      exact ⟨0,1,y,Or.inr one_ne_zero,fun p hp=>by
        change p∈({(a,y),(b,y),(c,z),(d,z)}:Finset Site) at hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl|rfl|rfl <;> simp [same]⟩
  · have four:Z.card=4:=Finset.card_eq_four.mpr ⟨(a,y),(b,y),(c,z),(d,z),by simp [ab.ne],by simp [same],by simp [same],by simp [same],by simp [same],by simp [cd.ne],rfl⟩
    exfalso;apply ok Z contained four;right
    apply hasBases_of_isosceles (contained.trans box)
    refine ⟨w.1,w.2,rfl,Or.inl ab.ne.symm,?_,?_,Or.inr ?_⟩
    · dsimp [w];ring
    · dsimp [w,LightTrapezoid.centerX,LightTrapezoid.centerY];linear_combination (a-b)*sums
    · dsimp [w,LightTrapezoid.centerY];omega

theorem restricted_upper (n:ℕ) (hn:2≤n) (S:Finset Site)
    (good:S⊆grid n ∧ ∀Z⊆S,Z.card=4→¬(straight Z∨hasBases n Z)) : 2*S.card+3≤5*n:=by
  let rows:=Finset.range n;let T:=rowChords n S
  have add:(∑y∈rows,(rowAt S y).card)=S.card:=by
    have maps (p:Site) (hp:p∈S):p.2.toNat∈rows:=by obtain ⟨_,_,a,b⟩:=grid_inside (good.1 hp);exact Finset.mem_range.mpr (by omega)
    have e:=Finset.card_eq_sum_card_fiberwise (f:=fun p:Site=>p.2.toNat) (s:=S) (t:=rows) (fun p hp=>maps p hp)
    apply Eq.trans _ e.symm
    apply Finset.sum_congr rfl;intro y _;congr 1;ext p;simp only [rowAt,Finset.mem_filter]
    constructor <;> rintro ⟨h,v⟩ <;> obtain ⟨_,_,a,_⟩:=grid_inside (good.1 h) <;> exact ⟨h,by omega⟩
  have chords:T.card=(∑y∈rows,(rowAt S y).card.choose 2):=by unfold T rowChords;rw [Finset.card_sigma];simp only [Finset.card_powersetCard];rfl
  have counted:T.card≤2*n-3:=by
    let D:=Finset.Icc (1:ℤ) (2*n-3)
    have labels (z) (mem:z∈T):rowSum z∈D:=by
      obtain ⟨a,b,ab,ha,hb,_,id⟩:=row_ends z mem
      obtain ⟨a0,an,_,_⟩:=grid_inside (good.1 ha);obtain ⟨b0,bn,_,_⟩:=grid_inside (good.1 hb)
      change 0≤a at a0;change b<(n:ℤ) at bn;rw [id];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have ub:=Finset.card_le_card_of_injOn (s:=T) (t:=D) rowSum (fun p hp=>labels p hp) (inject_sums good.1 good.2)
    apply ub.trans;dsimp only [D];rw [Int.card_Icc];omega
  have pointwise (y:ℕ) (_:y∈rows):2*(rowAt S y).card≤3+(rowAt S y).card.choose 2:=by
    have lim:=row_cap good.2 y;generalize (rowAt S y).card=k at *;interval_cases k <;> decide
  have sm:=Finset.sum_le_sum pointwise
  rw [←Finset.mul_sum,add,Finset.sum_add_distrib,←chords,Finset.sum_const,nsmul_eq_mul,show rows.card=n from Finset.card_range ..] at sm
  change 2*S.card≤n*3+T.card at sm
  omega

end
end NoFourCircle.SquareDeletion
