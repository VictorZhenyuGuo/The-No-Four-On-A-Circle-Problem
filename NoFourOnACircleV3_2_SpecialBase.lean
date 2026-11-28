import NoFourOnACircleV3_2_DeletionCounts
import NoFourOnACircleV3_2_OrdinaryOldSpread

/-! # A special pair in a light trapezoid must cross the bases -/
namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots RootTestGeometry
open LightTrapezoid JointPattern.Grid
noncomputable section

def crossingDir : Dir → Special
  | .row => .horizontal
  | .column => .vertical
  | .rising => .rising
  | .falling => .falling

theorem cross_eq (e : Dir) (p q : LightTrapezoid.Site) :
    parallel (dir e) (point p) (point q) ↔ (crossingDir e).A (q.1-p.1) (q.2-p.2)=0:=by
  cases e <;> simp [parallel,dir,point,crossingDir,Special.A] <;> omega

theorem primitive_special (e : Special) {a b : ℤ} (cop : Int.gcd a b=1) (h : e.A a b=0) : LightTrapezoid.height a b≤1:=by
  cases e with
  | horizontal=>
    change -b=0 at h
    have hb:b=0:=by omega
    subst b;simpa [LightTrapezoid.height] using cop.le
  | vertical=>change a=0 at h;subst a;simpa [LightTrapezoid.height] using cop.le
  | rising=>change a-b=0 at h;rw [sub_eq_zero] at h;subst b;simpa [LightTrapezoid.height] using cop.le
  | falling=>
    change a+b=0 at h
    have A : b= -a:=by omega
    subst b;simpa [LightTrapezoid.height] using cop.le

theorem same_base_off (e : Dir) {r : ℕ} (hr : 1≤r) {a b : ℤ} (cop : Int.gcd a b=1)
    (high : r<LightTrapezoid.height a b) (p q : LightTrapezoid.Site) (t : ℤ)
    (x : q.1-p.1=t*a) (y : q.2-p.2=t*b) (ne : p≠q) :
    ¬parallel (dir e) (point p) (point q):=by
  intro h
  have v:=(cross_eq e p q).mp h
  have tn : t≠0:=by intro z;rw [z,zero_mul] at x y;apply ne;apply Prod.ext <;> omega
  have prod : t*(crossingDir e).A a b=0:=by
    rw [x,y] at v
    cases e <;> simp only [crossingDir,Special.A] at v ⊢ <;> linear_combination v
  have small:=primitive_special _ cop ((mul_eq_zero.mp prod).resolve_left tn)
  omega

theorem special_symm (e : Dir) (p q : LightTrapezoid.Site) :
    parallel (dir e) (point p) (point q) → parallel (dir e) (point q) (point p):=by
  unfold parallel;intro h;linear_combination -h

def reverseLower (x : LightTrapezoid.Site) (z : Shape) : LightTrapezoid.Site×Shape:=(z.q,⟨x,z.r,z.s⟩)
def reverseUpper (x : LightTrapezoid.Site) (z : Shape) : LightTrapezoid.Site×Shape:=(x,⟨z.q,z.s,z.r⟩)

theorem reverse_lower {n a b x z} (h : Trapezoid n a b x z) :
    let t:=reverseLower x z
    Trapezoid n a b t.1 t.2 ∧ shapeKey t=shapeKey (x,z):=by
  obtain ⟨i,j,k,l,⟨u,v,un,ux,uy,vx,vy⟩,normal,mid⟩:=h
  refine ⟨⟨j,i,k,l,⟨-u,v,neg_ne_zero.mpr un,by dsimp [reverseLower];linear_combination -ux,
    by dsimp [reverseLower];linear_combination -uy,vx,vy⟩,?_,?_⟩,?_⟩
  · simpa [reverseLower,centerX,centerY,sub_sub,add_comm x.1 z.q.1,add_comm x.2 z.q.2] using normal
  · simpa [reverseLower,centerX,centerY,sub_sub,add_comm x.1 z.q.1,add_comm x.2 z.q.2] using mid
  · ext p;simp [shapeKey,reverseLower];tauto

theorem reverse_upper {n a b x z} (h : Trapezoid n a b x z) :
    let t:=reverseUpper x z
    Trapezoid n a b t.1 t.2 ∧ shapeKey t=shapeKey (x,z):=by
  obtain ⟨i,j,k,l,⟨u,v,un,ux,uy,vx,vy⟩,normal,mid⟩:=h
  refine ⟨⟨i,j,l,k,⟨u,-v,un,ux,uy,by dsimp [reverseUpper];linear_combination -vx,
    by dsimp [reverseUpper];linear_combination -vy⟩,?_,?_⟩,?_⟩
  · simpa [reverseUpper,centerX,centerY,add_comm z.r.1 z.s.1,add_comm z.r.2 z.s.2] using normal
  · simpa [reverseUpper,centerX,centerY,add_comm z.r.1 z.s.1,add_comm z.r.2 z.s.2] using mid
  · ext p;simp [shapeKey,reverseUpper];tauto

end
end NoFourCircle.SquareDeletion
