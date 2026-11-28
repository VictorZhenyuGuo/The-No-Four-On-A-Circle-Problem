import NoFourOnACircleV3_2_DeletionCounts
import Mathlib.Data.Finset.Sort

/-! # Canonical abscissa order and the primitive direction of four points on a line -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots FirstDirections FirstLineGraph FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

def straight (Z : Finset ThirdLayer.Site) : Prop :=
  ∃a b c : ℤ,(a≠0 ∨ b≠0) ∧ ∀p∈Z,a*p.1+b*p.2=c

def heavyLine (r : ℕ) (Z : Finset ThirdLayer.Site) : Prop:=
  ∃d∈FirstDirections.heavy r,∃p : ThirdLayer.Site,∀q∈Z,ThirdLayer.aligned d p q=true

theorem collinear_straight {p q r s : GridPoint} (h : Collinear p q r s) :
    straight (fourSites p q r s):=by
  obtain ⟨v,zero,nz,hq,hr,hs⟩:=h
  refine ⟨v.x,v.y,v.x*p.x+v.y*p.y,nz,?_⟩
  intro u hu
  change u∈([p,q,r,s].map ThirdLayer.PopulationTransfer.loc).toFinset at hu
  simp only [List.mem_toFinset,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with h|h|h|h <;> subst u <;> simp only [ThirdLayer.PopulationTransfer.loc,liftDot,liftDifference,zero,zero_mul,add_zero] at * <;> linarith

theorem abscissa_order (Z : Finset ThirdLayer.Site) (four : Z.card=4) (inj : (Z:Set ThirdLayer.Site).InjOn Prod.fst) :
    ∃z : CollinearEnumeration.Quad,colKey z=Z ∧ z.p.1<z.q.1 ∧ z.q.1<z.r.1 ∧ z.r.1<z.s.1:=by
  let X:=Z.image Prod.fst
  have size : X.card=4:=(Finset.card_image_of_injOn inj).trans four
  let f:Fin 4→ℤ:=X.orderEmbOfFin size
  have inc : StrictMono f:=(X.orderEmbOfFin size).strictMono
  have get (i : Fin 4) : ∃p∈Z,p.1=f i:=Finset.mem_image.mp (X.orderEmbOfFin_mem size i)
  let z (i : Fin 4):=(get i).choose
  have mem (i) : z i∈Z:=(get i).choose_spec.1
  have val (i) : (z i).1=f i:=(get i).choose_spec.2
  refine ⟨⟨z 0,z 1,z 2,z 3⟩,?_,?_,?_,?_⟩
  · ext p
    change p∈({z 0,z 1,z 2,z 3}:Finset _) ↔ p∈Z
    constructor
    · simp only [Finset.mem_insert,Finset.mem_singleton];rintro (rfl|rfl|rfl|rfl) <;> exact mem _
    · intro hp
      obtain ⟨i,h⟩:=(X.orderIsoOfFin size).surjective ⟨p.1,Finset.mem_image_of_mem _ hp⟩
      have zip : (z i).1=p.1:=(val _).trans (congrArg Subtype.val h)
      have eq:=inj (mem i) hp zip
      rw [←eq];fin_cases i <;> simp
  all_goals change (z _).1 < (z _).1;rw [val,val];apply inc;decide

theorem grid_inside {n} {x : ThirdLayer.Site} (h : x∈grid n) : CollinearEnumeration.inside n x:=by
  obtain ⟨a,ax,bx⟩:=Finset.mem_image.mp (Finset.mem_product.mp h).1
  obtain ⟨b,ay,by'⟩:=Finset.mem_image.mp (Finset.mem_product.mp h).2
  have A:=Finset.mem_range.mp ax;have B:=Finset.mem_range.mp ay
  change (a:ℤ)=x.1 at bx;change (b:ℤ)=x.2 at by'
  unfold CollinearEnumeration.inside;omega

theorem normal_data {n} (p s : ThirdLayer.Site) (pg : p∈grid n) (sg : s∈grid n) (inc : p.1<s.1) :
    let d:=CollinearEnumeration.reducedDirection p s
    let g:ℤ:=Int.gcd (s.1-p.1) (s.2-p.2)
    0<d.1 ∧ Int.gcd d.1 d.2=1 ∧ g*d.1=s.1-p.1 ∧ g*d.2=s.2-p.2 ∧ 0<g ∧ height d≤n:=by
  intro d g
  have nz : s.1-p.1≠0:=by omega
  have G : 0<g:=by dsimp only [g];exact_mod_cast (Int.gcd_pos_of_ne_zero_left (s.2-p.2) nz)
  have X : g*d.1=s.1-p.1:=Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have Y : g*d.2=s.2-p.2:=Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have prim : Int.gcd d.1 d.2=1:=Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left nz
  refine ⟨Int.pos_of_mul_pos_right (show 0<g*d.1 by rw [X];omega) G,prim,X,Y,G,?_⟩
  obtain ⟨p1,p2,p3,p4⟩:=grid_inside pg;obtain ⟨s1,s2,s3,s4⟩:=grid_inside sg
  have g1 : 1≤g.natAbs:=Int.natAbs_pos.mpr G.ne'
  have bound (v t : ℤ) (eq : g*v=t) (lim : t.natAbs≤n) : v.natAbs≤n:=by
    have id:=congrArg Int.natAbs eq;rw [Int.natAbs_mul] at id
    exact (Nat.le_mul_of_pos_left _ g1).trans (id ▸ lim)
  apply max_le (bound _ _ X _) (bound _ _ Y _)
  all_goals omega

end
end NoFourCircle.SquareDeletion
