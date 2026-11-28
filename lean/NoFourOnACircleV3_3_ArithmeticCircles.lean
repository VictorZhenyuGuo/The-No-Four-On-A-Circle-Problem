import NoFourOnACircleV3_2_EuclideanSemantics
import NoFourOnACircleV3_3_ArithmeticFactorizations
import Mathlib.Data.Int.Interval

/-! # An integer encoding of lattice points on a circle

The explicit determinant formulas clear the denominators of the circle
through the origin and two noncollinear lattice points. The resulting map
is injective and takes every lattice point on that circle to a representation
of one fixed integer as a sum of two squares.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
open EuclideanSemantics
noncomputable section

def origin : GridPoint := ⟨0,0⟩
def triangleQ (p q : GridPoint) : ℤ := p.x*q.y-q.x*p.y
def triangleA (p q : GridPoint) : ℤ := (p.x^2+p.y^2)*q.y-(q.x^2+q.y^2)*p.y
def triangleB (p q : GridPoint) : ℤ := p.x*(q.x^2+q.y^2)-q.x*(p.x^2+p.y^2)

/-- The determinant equation gives an integral equation for the circle. -/
theorem circle_integral_equation (p q z : GridPoint)
    (h : RealConcyclic origin p q z) :
    triangleQ p q * (z.x^2+z.y^2) = triangleA p q*z.x+triangleB p q*z.y := by
  have hdet := determinant_zero_of_realConcyclic h
  dsimp [liftedDet,liftDifference,liftDot,liftCross,origin] at hdet
  dsimp [triangleQ,triangleA,triangleB]
  linear_combination hdet

/-- Clearing the center denominator yields a point on a circle of integer
squared radius. -/
def circleEncoding (A B Q : ℤ) (z : GridPoint) : ℤ × ℤ :=
  (2*Q*z.x-A,2*Q*z.y-B)

theorem circleEncoding_injective (A B Q : ℤ) (hQ : Q ≠ 0) :
    Function.Injective (circleEncoding A B Q) := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [circleEncoding] at hx hy
  have nz : (2:ℤ)*Q ≠ 0 := mul_ne_zero (by norm_num) hQ
  have mx : p.x=q.x := mul_left_cancel₀ nz (sub_left_inj.mp hx)
  have my : p.y=q.y := mul_left_cancel₀ nz (sub_left_inj.mp hy)
  cases p;cases q;cases mx;cases my;rfl

theorem circleEncoding_norm (p q z : GridPoint) (h : RealConcyclic origin p q z) :
    (circleEncoding (triangleA p q) (triangleB p q) (triangleQ p q) z).1^2+
    (circleEncoding (triangleA p q) (triangleB p q) (triangleQ p q) z).2^2 =
      triangleA p q^2+triangleB p q^2 := by
  have eq := circle_integral_equation p q z h
  dsimp [circleEncoding]
  linear_combination (4*triangleQ p q)*eq

/-- The cleared radius depends on the three chord lengths, with no
circumradius hypothesis. -/
theorem triangle_norm_identity (p q : GridPoint) :
    triangleA p q^2+triangleB p q^2 =
      (p.x^2+p.y^2)*(q.x^2+q.y^2)*((p.x-q.x)^2+(p.y-q.y)^2) := by
  dsimp [triangleA,triangleB]
  ring

theorem triangle_norm_pos (p q : GridPoint) (hQ : triangleQ p q ≠ 0) :
    0 < triangleA p q^2+triangleB p q^2 := by
  have nonneg := add_nonneg (sq_nonneg (triangleA p q)) (sq_nonneg (triangleB p q))
  apply lt_of_le_of_ne nonneg
  intro hz
  have az : triangleA p q=0 := by nlinarith [sq_nonneg (triangleB p q)]
  have bz : triangleB p q=0 := by nlinarith [sq_nonneg (triangleA p q)]
  have hp : triangleQ p q*(p.x^2+p.y^2)=triangleA p q*p.x+triangleB p q*p.y := by
    dsimp [triangleQ,triangleA,triangleB]
    ring
  rw [az,bz,zero_mul,zero_mul,add_zero] at hp
  have p0 := (mul_eq_zero.mp hp).resolve_left hQ
  have px : p.x=0 := by nlinarith [sq_nonneg p.y]
  have py : p.y=0 := by nlinarith [sq_nonneg p.x]
  exact hQ (by simp [triangleQ,px,py])

/-- Three distinct points on a real circle cannot be collinear. -/
theorem triangleQ_ne_of_realConcyclic (p q z : GridPoint)
    (h : RealConcyclic origin p q z) (hp : p≠origin) (hq : q≠origin) (hpq : p≠q) :
    triangleQ p q≠0 := by
  intro hQ
  obtain ⟨a,b,r,circ⟩ := h
  have hc0 := circ origin (by simp)
  have hcp := circ p (by simp)
  have hcq := circ q (by simp)
  dsimp [OnRealCircle,origin] at hc0 hcp hcq
  have qr : (p.x:ℝ)*q.y-(q.x:ℝ)*p.y=0 := by exact_mod_cast hQ
  have az : triangleA p q=0 := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    dsimp [triangleA]
    push_cast
    linear_combination (q.y:ℝ)*hcp-(p.y:ℝ)*hcq+((p.y:ℝ)-q.y)*hc0+2*a*qr
  have bz : triangleB p q=0 := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    dsimp [triangleB]
    push_cast
    linear_combination (p.x:ℝ)*hcq-(q.x:ℝ)*hcp+((q.x:ℝ)-p.x)*hc0+2*b*qr
  have nn (w : GridPoint) (hw : w≠origin) : w.x^2+w.y^2≠0 := by
    intro eq
    have wx : w.x=0 := by nlinarith [sq_nonneg w.y]
    have wy : w.y=0 := by nlinarith [sq_nonneg w.x]
    apply hw
    cases w
    simp_all [origin]
  have nd : (p.x-q.x)^2+(p.y-q.y)^2≠0 := by
    intro eq
    have px : p.x=q.x := by nlinarith [sq_nonneg (p.y-q.y)]
    have py : p.y=q.y := by nlinarith [sq_nonneg (p.x-q.x)]
    apply hpq
    cases p;cases q;cases px;cases py;rfl
  have eq := triangle_norm_identity p q
  rw [az,bz,zero_pow (by decide),zero_add] at eq
  exact (mul_ne_zero (mul_ne_zero (nn p hp) (nn q hq)) nd) eq.symm

/-- A diameter bound gives a sixth-power bound on the integer squared radius
in the representation problem, including circles of very large circumradius. -/
theorem triangle_norm_le_of_diameter (p q : GridPoint) (D : ℝ)
    (hp : (p.x:ℝ)^2+(p.y:ℝ)^2 ≤ D^2)
    (hq : (q.x:ℝ)^2+(q.y:ℝ)^2 ≤ D^2)
    (hpq : ((p.x:ℝ)-q.x)^2+((p.y:ℝ)-q.y)^2 ≤ D^2) :
    ((triangleA p q^2+triangleB p q^2:ℤ):ℝ) ≤ D^6 := by
  rw [triangle_norm_identity]
  push_cast
  calc
    _ ≤ (D^2)*(D^2)*(D^2) :=
      mul_le_mul (mul_le_mul hp hq (by positivity) (sq_nonneg D)) hpq
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Finite set of all integer representations of `n` as a sum of two squares. -/
def sumTwoSquares (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter fun z => z.1^2+z.2^2=n

theorem mem_sumTwoSquares (n : ℕ) (z : ℤ × ℤ) :
    z ∈ sumTwoSquares n ↔ z.1^2+z.2^2=(n:ℤ) := by
  classical
  simp only [sumTwoSquares,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have n0 : (0:ℤ)≤n := Int.natCast_nonneg _
    have x : -(n:ℤ)≤z.1 ∧ z.1≤n := by
      constructor <;> nlinarith [sq_nonneg z.2]
    have y : -(n:ℤ)≤z.2 ∧ z.2≤n := by
      constructor <;> nlinarith [sq_nonneg z.1]
    exact ⟨⟨x,y⟩,h⟩

/-- The number of lattice points on a fixed circle is at most the number of
representations of its cleared squared radius as a sum of two squares. -/
theorem circle_card_le_sumTwoSquares (p q : GridPoint) (hQ : triangleQ p q ≠ 0)
    (S : Finset GridPoint) (hc : ∀ z ∈ S, RealConcyclic origin p q z) :
    S.card ≤ (sumTwoSquares (triangleA p q^2+triangleB p q^2).natAbs).card := by
  classical
  let f := circleEncoding (triangleA p q) (triangleB p q) (triangleQ p q)
  have hf : Function.Injective f := circleEncoding_injective _ _ _ hQ
  rw [← Finset.card_image_of_injective S hf]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  apply (mem_sumTwoSquares _ _).mpr
  rw [Int.natCast_natAbs,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact circleEncoding_norm p q w (hc w hw)

end
end NoFourCircle.Arithmetic
