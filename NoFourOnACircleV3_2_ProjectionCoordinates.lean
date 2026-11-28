import NoFourOnACircleV3_2_SquareProjection
import NoFourOnACircleV3_2_SpecialAxisLoad

/-! # Square lines of all four special directions and their common integer labels -/
namespace NoFourCircle.SpecialProjection
open SpecialRanks RootTestGeometry JointPattern.Grid PaperPattern.Rejection
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
noncomputable section

def diag : Key→Bool | .row | .column=>false | _=>true

def straight (n : ℕ) (e : Key) (p : GridPoint) : ℤ×ℤ :=
  match e with
  | .row => (p.x,p.y)
  | .column => (p.y,p.x)
  | .rising => (p.x,p.y)
  | .falling => ((n:ℤ)-1-p.x,p.y)

def lineKeys (n : ℕ) (e : Key) : List (Bool×ℕ) :=
  if diag e then (List.range n).map (false,·) ++ [(true,n)] ++ (List.range n).map (true,·) else (List.range n).map (false,·)

def size (n : ℕ) (e : Key) (k : Bool×ℕ) := if diag e then k.2 else n

def address (n : ℕ) (e : Key) (p : GridPoint) : Bool×ℕ :=
  let (x,y):=straight n e p
  if diag e then if x>y then (false,((n:ℤ)-x+y).toNat) else (true,((n:ℤ)-y+x).toNat) else (false,y.toNat)

def rankOn (n : ℕ) (e : Key) (p : GridPoint) :=
  let (x,y):=straight n e p
  (if diag e then min x y else x).toNat

def label (n : ℕ) (e : Key) (s : ℤ) : ℤ :=
  match e with
  | .row | .column => s
  | .rising => 2*s
  | .falling => 2*((n:ℤ)-1-s)

theorem spectrum (n : ℕ) (e : Key) : (lineKeys n e).map (size n e)=CyclicProjection.spectrum n (diag e) := by
  cases e <;> simp [lineKeys,size,diag,CyclicProjection.spectrum,Function.comp_def,List.map_const']

theorem addr_mem (n : ℕ) (e : Key) {p : GridPoint} (hp : p∈squarePoints n) : address n e p∈lineKeys n e := by
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  cases e <;> simp [address,lineKeys,diag,straight] <;> (try split_ifs) <;> (try simp) <;> omega

theorem coord_size (n : ℕ) (e : Key) {p : GridPoint} (hp : p∈squarePoints n) :
    (lineSites n (dir e) p).length=size n e (address n e p) := by
  have h:=congrArg List.length (key_interval n e p hp)
  simp only [List.length_map,List.length_range'] at h;rw [h]
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  cases e <;> simp [lower,upper,size,straight,diag,address] <;> split <;> simp <;> omega

theorem coord_rank (n : ℕ) (e : Key) {p q : GridPoint} (hp : p∈squarePoints n) (hq : q∈lineSites n (dir e) p) :
    (lineSites n (dir e) p).idxOf q=rankOn n e q := by
  have val:=rank n e hp hq
  obtain ⟨a,b⟩:=List.mem_filter.mp hq
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  obtain ⟨qx,qX,qy,qY⟩:=mem_rectanglePoints_iff.mp a
  have ori:=of_decide_eq_true b
  have ri:=congrArg Int.toNat val
  rw [Int.toNat_natCast] at ri;rw [ri]
  cases e <;> simp [dir,major,lower,rankOn,straight,diag,parallel] at ori ⊢ <;> apply congrArg Int.toNat <;> simp only [min_def,max_def] <;> split_ifs <;> omega

theorem addr_eq (n : ℕ) (e : Key) {p q : GridPoint} (along : parallel (dir e) p q) : address n e p=address n e q := by
  cases e <;> simp [parallel,dir,address,straight,diag] at along ⊢ <;> (try split_ifs) <;> (try simp) <;> omega

def reconstruct (n : ℕ) (e : Key) (k : Bool×ℕ) (i : ℕ) : ℤ×ℤ :=
  if diag e then if k.1 then (i,(n:ℤ)-k.2+i) else ((n:ℤ)-k.2+i,i) else (i,k.2)

private theorem read (n : ℕ) (e : Key) {p : GridPoint} (hp:p∈squarePoints n) :
    reconstruct n e (address n e p) (rankOn n e p)=straight n e p := by
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  cases e <;> simp only [reconstruct,address,rankOn,straight,diag,if_false,if_true,min_def] <;>
    (try split_ifs) <;> simp (disch:=omega) only [Bool.false_eq_true,if_false,if_true,Int.toNat_of_nonneg,Prod.mk.injEq] <;> try omega
  all_goals simp_all <;> omega

theorem addr_inj (n : ℕ) (e : Key) {p q : GridPoint} (hp : p∈squarePoints n) (hq : q∈squarePoints n)
    (ad : address n e p=address n e q) (rk : rankOn n e p=rankOn n e q) : p=q := by
  have eq:=read n e hp;rw [ad,rk,read n e hq] at eq
  cases p;cases q;congr 1 <;> cases e <;> simp [straight] at eq ⊢ <;> omega

theorem rank_polar (n : ℕ) (e : Key) {p q : GridPoint} (hp : p∈squarePoints n) (hq : q∈squarePoints n)
    (along : parallel (dir e) p q) (s : ℤ) : Pools.polar (dir e) p q=label n e s ↔
    (rankOn n e p:ℤ)+rankOn n e q=s-((n-size n e (address n e p):ℕ):ℤ) := by
  obtain ⟨px,xn,py,yn⟩:=mem_rectanglePoints_iff.mp hp
  obtain ⟨qx,qX,qy,qY⟩:=mem_rectanglePoints_iff.mp hq
  cases e <;> simp [rankOn,size,address,diag,straight,label,dir,Pools.polar,parallel,min_def] at along ⊢ <;> (try split_ifs) <;> simp_all <;> omega

end
end NoFourCircle.SpecialProjection
