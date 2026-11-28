import NoFourOnACircleV3_2_FirstAverage
import Mathlib.Data.List.Sort

/-! # Ranks of the four special lines in the actual grid enumeration -/
namespace NoFourCircle.SpecialRanks
open RootTestGeometry JointPattern.Grid
abbrev Key := FourDirectionLaw.SpecialDirection
def major : Key→GridPoint→ℤ
  | .row,p=>p.x
  | _,p=>p.y

def lower (n : ℕ) : Key→GridPoint→ℤ
  | .row,_ | .column,_ => 0
  | .rising,p => max 0 (p.y-p.x)
  | .falling,p => max 0 (p.x+p.y+1-n)

def upper (n : ℕ) : Key→GridPoint→ℤ
  | .row,_ | .column,_ => n
  | .rising,p => min n ((n:ℤ)+p.y-p.x)
  | .falling,p => min n (p.x+p.y+1)

def atKey : Key→GridPoint→ℤ→GridPoint
  | .row,p,i=>⟨i,p.y⟩
  | .column,p,i=>⟨p.x,i⟩
  | .rising,p,i=>⟨p.x+i-p.y,i⟩
  | .falling,p,i=>⟨p.x+p.y-i,i⟩

private def before (p q : GridPoint) := p.y<q.y ∨ p.y=q.y ∧ p.x<q.x

private theorem order (n y m : ℕ) : (gridRowsFrom n y m).Pairwise before := by
  induction m generalizing y with
  | zero => simp [gridRowsFrom]
  | succ m ih =>
    rw [gridRowsFrom,List.pairwise_append,List.pairwise_map]
    refine ⟨List.pairwise_lt_range.imp (fun {a b} h=>Or.inr ⟨rfl,by change (a:ℤ)<(b:ℤ);exact_mod_cast h⟩),ih _,?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
    exact Or.inl (by have := (mem_gridRowsFrom_iff.mp hb).2.2.1;dsimp;omega)

private theorem line_mem (n : ℕ) (e : Key) (b x : GridPoint) :
    x∈lineSites n (dir e) b ↔ x∈squarePoints n ∧ parallel (dir e) b x := by
  simp [lineSites]

private theorem sorted (n : ℕ) (e : Key) (b : GridPoint) :
    ((lineSites n (dir e) b).map (fun p=>(major e p).toNat)).Pairwise (·<·) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p:=(order n 0 n).sublist List.filter_sublist)
  intro a b' ha hb h
  obtain ⟨aa,da⟩:=(line_mem n e b a).mp ha
  obtain ⟨bb,db⟩:=(line_mem n e b b').mp hb
  have m:=mem_rectanglePoints_iff.mp aa
  have m':=mem_rectanglePoints_iff.mp bb
  cases e <;> simp [before,parallel,dir,major] at * <;> omega

private theorem bounds (n : ℕ) (e : Key) {b x : GridPoint} (h : x∈lineSites n (dir e) b) :
    lower n e b≤major e x ∧ major e x<upper n e b := by
  obtain ⟨board,along⟩:=(line_mem ..).mp h
  have all:=mem_rectanglePoints_iff.mp board
  cases e <;> simp [lower,upper,major,parallel,dir] at * <;> omega

private theorem range_site (n : ℕ) (e : Key) {b : GridPoint} (hb : b∈squarePoints n) {i : ℤ}
    (lo : lower n e b ≤ i) (hi : i < upper n e b) :
    atKey e b i∈lineSites n (dir e) b ∧ major e (atKey e b i)=i := by
  have all:=mem_rectanglePoints_iff.mp hb
  rw [line_mem,show squarePoints n=rectanglePoints n n from rfl,mem_rectanglePoints_iff]
  cases e <;> simp [lower,upper,major,parallel,atKey,dir] at * <;> omega

theorem key_interval (n : ℕ) (e : Key) (b : GridPoint) (hb : b∈squarePoints n) :
    (lineSites n (dir e) b).map (fun p=>(major e p).toNat)=
      List.range' (lower n e b).toNat ((upper n e b-lower n e b).toNat) := by
  let lo:=lower n e b
  let hi:=upper n e b
  have lp : 0≤lo := by cases e <;> simp [lo,lower]
  have seq:=sorted n e b
  have seq' := (List.pairwise_lt_range' (s:=lo.toNat) (n:=(hi-lo).toNat))
  apply List.Perm.eq_of_pairwise' seq seq'
  apply (List.perm_ext_iff_of_nodup seq.nodup seq'.nodup).mpr
  intro k
  rw [List.mem_map,List.mem_range']
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,b'⟩:=bounds n e hp
    change lo≤_ at a
    change _<hi at b'
    refine ⟨(major e p-lo).toNat,by omega,by omega⟩
  · rintro ⟨j,lim,eq⟩
    change j<(hi-lo).toNat at lim
    change k=lo.toNat+1*j at eq
    obtain ⟨mem,val⟩:=range_site n e hb (i:=(k:ℤ)) (by change lo≤_;omega) (by change _<hi;omega)
    exact ⟨_,mem,by rw [val,Int.toNat_natCast]⟩

/-- The indices are consecutive in x for rows and in y for all other
special directions. This includes the short lines at the four corners. -/
theorem rank (n : ℕ) (e : Key) {b p : GridPoint} (hb : b∈squarePoints n) (hp : p∈lineSites n (dir e) b) :
    ((lineSites n (dir e) b).idxOf p:ℤ)=major e p-lower n e b := by
  let L:=lineSites n (dir e) b
  let ix:=L.idxOf p
  have il : ix<L.length:=List.idxOf_lt_length_of_mem hp
  let ls:=L.map (fun p=>(major e p).toNat)
  have ll : ix<ls.length := by simpa [ls] using il
  have element : ls[ix]= (major e p).toNat := by
    simp only [ls,List.getElem_map,ix,List.getElem_idxOf]
  have eqn:=key_interval n e b hb
  change ls=_ at eqn
  simp only [eqn,List.getElem_range',one_mul] at element
  have h0 : 0≤lower n e b := by cases e <;> simp [lower]
  have z:=(bounds n e hp).1
  change (ix:ℤ)=_
  omega

end NoFourCircle.SpecialRanks
