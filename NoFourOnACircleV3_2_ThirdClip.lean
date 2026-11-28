import NoFourOnACircleV3_2_JointPopulation
/-! # Fractional simultaneous clipping and the third thinning's abort probability -/
namespace NoFourCircle.ThirdClipping
open NibbleProcess SecondMatching
noncomputable section

def inc (G : FiniteTypedHypergraph) (p : G.Edge) (v : G.Vertex) := decide (v∈G.verticesOf p)

def clipped (G : FiniteTypedHypergraph) (xs : List G.Edge) (raw : G.Edge→ℚ) (capacity : G.Vertex→ℚ) (p : G.Edge) :=
  if p∈xs then FractionalClipping.clipped xs (List.finRange G.vertexCount) (inc G) raw capacity p else 0

theorem bounds (G : FiniteTypedHypergraph) (xs : List G.Edge) (raw : G.Edge→ℚ)
    (cap : G.Vertex→ℚ) (rp : ∀p,0≤raw p) (cp : ∀v,0≤cap v) :
    (∀p,0≤clipped G xs raw cap p ∧ clipped G xs raw cap p≤raw p) ∧
    (∀v,FractionalClipping.degree xs (inc G) (clipped G xs raw cap) v≤cap v) ∧
    FractionalClipping.total xs (fun p=>raw p-clipped G xs raw cap p)≤
      FractionalClipping.total (List.finRange G.vertexCount) (fun v=>
        FractionalClipping.excess (FractionalClipping.degree xs (inc G) raw v) (cap v)) := by
  have h:=FractionalClipping.simultaneous_clipping xs (List.finRange G.vertexCount) (inc G) raw cap
    (fun p _=>rp p) (fun v _=>cp v)
  constructor
  · intro p;by_cases hp:p∈xs
    · simpa only [clipped,if_pos hp] using h.1 p hp
    · simp [clipped,hp,rp]
  constructor
  · intro v;apply le_trans _ (h.2.1 v (List.mem_finRange v));apply le_of_eq
    apply congrArg List.sum;apply List.map_congr_left;intro p hp
    simp only [clipped,if_pos hp]
  · apply le_trans _ h.2.2;apply le_of_eq
    apply congrArg List.sum;apply List.map_congr_left;intro p hp
    simp only [clipped,if_pos hp]

def coin (G : FiniteTypedHypergraph) (xs : List G.Edge) (raw : G.Edge→ℚ) (cap : G.Vertex→ℚ) (W : ℚ) (p : G.Edge) :=
  clipped G xs raw cap p/W

theorem coin_valid (G : FiniteTypedHypergraph) (xs : List G.Edge) (raw : G.Edge→ℚ) (cap : G.Vertex→ℚ)
    (W : ℚ) (wp : 0<W) (rw : ∀p,0≤raw p∧raw p≤W) (cp : ∀v,0≤cap v) (p : G.Edge) :
    0≤coin G xs raw cap W p ∧ coin G xs raw cap W p≤1 :=
  let b:=(bounds G xs raw cap (fun x=>(rw x).1) cp).1 p
  ⟨div_nonneg b.1 wp.le,(div_le_one wp).mpr (b.2.trans (rw p).2)⟩

private theorem divided (G : FiniteTypedHypergraph) (xs : List G.Edge) (q : G.Edge→ℚ) (W : ℚ) (v : G.Vertex) :
    meanLoad xs (fun p=>q p/W) (fun p=>inc G p v)=FractionalClipping.degree xs (inc G) q v/W := by
  induction xs with
  | nil => simp [meanLoad,FractionalClipping.degree,FractionalClipping.total]
  | cons p xs ih =>
    change (if _ then _ else _)+meanLoad xs _ _ = ((if _ then _ else _)+FractionalClipping.degree xs _ _ _)/W
    rw [ih,add_div];cases h:inc G p v <;> simp [h]

theorem thinning_tail (G : FiniteTypedHypergraph) (xs : List G.Edge) (raw : G.Edge→ℚ)
    (θ : G.VertexType→ℚ) (n σ W floor : ℚ) (wp : 0<W) (np : 0≤n) (sp : 0≤σ ∧ σ≤1) (fp : 0≤floor)
    (th : ∀i,floor≤θ i) (rawBound : ∀p,0≤raw p ∧ raw p≤W) :
    let cap := fun v=>θ (G.vertexType v)*n
    let pos : ∀v,0≤cap v := fun v=>mul_nonneg (fp.trans (th (G.vertexType v))) np
    let p:=coin G xs raw cap W
    let valid:=coin_valid G xs raw cap W wp rawBound pos
    (((randomSubset xs p valid).expect (fun ys=>indicator (!(degreePass G θ ((1+σ)*n/W) ys)))):ℝ)≤
      G.vertexCount*Real.exp (-((σ:ℝ)^2)*((floor:ℝ)*n/W)/32) := by
  let cap:=fun v:G.Vertex=>θ (G.vertexType v)*n
  have pos (v) : 0≤cap v := mul_nonneg (fp.trans (th _)) np
  let p:=coin G xs raw cap W;let valid:=coin_valid G xs raw cap W wp rawBound pos
  let u:=fun v=>cap v/W
  have per:= (bounds G xs raw cap (fun x=>(rawBound x).1) pos).2.1
  have hs : 0≤σ/2 ∧ σ/2≤1:=by constructor <;> linarith [sp.1,sp.2]
  have lo : 0≤floor*n/W:=div_nonneg (mul_nonneg fp np) wp.le
  have leu (v) : floor*n/W≤u v:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (th _) np) wp.le
  have bu (v) : meanLoad xs p (fun e=>decide (v∈G.verticesOf e))≤(1+σ/2)*u v:=by
    apply le_trans _ (le_mul_of_one_le_left (lo.trans (leu v)) (by linarith [hs.1]))
    exact (divided G xs _ W v).le.trans (div_le_div_of_nonneg_right (per v) wp.le)
  have ct (ys : List G.Edge) : degreePass G θ ((1+σ)*n/W) ys=
      degreeCheck (⟨[],ys⟩ : State G) (fun v=>(1+2*(σ/2))*u v) := by
    unfold degreePass;congr 1;funext v;dsimp [u,cap];ring
  have est:=simultaneous_clipped_degrees G xs p valid (σ/2) (floor*n/W) u hs lo leu bu
  dsimp only
  simp_rw [ct]
  apply est.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  push_cast
  exact le_of_eq (by ring)

end
end NoFourCircle.ThirdClipping
