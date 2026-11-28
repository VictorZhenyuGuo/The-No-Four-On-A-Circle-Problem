import NoFourOnACircleV3_2_AsymmetricFamily
import NoFourOnACircleV3_2_AllReflectionAxes

namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.MergedRootLines FirstDirections FirstSource FirstLineGraph
open TwoColourPopulation PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

theorem orient_primitive {r} (a b : ℤ) (cop : Int.gcd a b=1) (low : LightTrapezoid.height a b≤r) :
    ∃i : Index r,direction r i=(a,b) ∨ direction r i=(-a,-b):=by
  have get (d) (hd : d∈FirstDirections.heavy r) : ∃i : Index r,direction r i=d:=
    List.mem_iff_get.mp (Finset.mem_toList.mpr hd : d∈inventory r)
  by_cases h : forward (a,b)
  · obtain ⟨i,eq⟩:=get (a,b) (Finset.mem_filter.mpr ⟨(mem_box ..).mpr low,h,cop⟩)
    exact ⟨i,Or.inl eq⟩
  · have nz : a≠0 ∨ b≠0:=by by_contra! h;obtain ⟨rfl,rfl⟩:=h;norm_num at cop
    have pos : forward (-a,-b):=by unfold forward at *;dsimp at *;omega
    have neg : height (-a,-b)≤r:=by simpa [height,LightTrapezoid.height] using low
    obtain ⟨i,eq⟩:=get (-a,-b) (Finset.mem_filter.mpr ⟨(mem_box ..).mpr neg,pos,by simpa using cop⟩)
    exact ⟨i,Or.inr eq⟩

theorem heavy_bases {c n} (E : Construction c n) {x : ThirdLayer.Site} {z : LightTrapezoid.Shape}
    (four : (shapeKey (x,z)).card=4) (a b : ℤ) (cop : Int.gcd a b=1)
    (low : LightTrapezoid.height a b≤R n) (shape : LightTrapezoid.Trapezoid n a b x z) :
    x≠z.q ∧ z.r≠z.s ∧ (model E).heavy x z.q=true ∧ (model E).heavy z.r z.s=true ∧
    ProbeGraph.axisOf x z.q=ProbeGraph.axisOf z.r z.s ∧ x≠z.r ∧ x≠z.s:=by
  have noeq {p q s t : ThirdLayer.Site} (card : ({p,q,s,t}:Finset _).card=4) :
        p≠q ∧ s≠t ∧ p≠s ∧ p≠t:=by
    have size (i j k : ThirdLayer.Site) : ({i,j,k}:Finset _).card≤3:=by
      calc _≤({j,k}:Finset _).card+1:=Finset.card_insert_le .. 
           _≤({k}:Finset _).card+1+1:=Nat.add_le_add_right (Finset.card_insert_le ..) _
           _=3:=by simp
    constructor
    · intro h;subst q;simp only [Finset.insert_idem] at card;have:=size p s t;omega
    constructor
    · intro h;subst t;simp only [Finset.pair_eq_singleton] at card;have:=size p q s;omega
    constructor
    · intro h;subst s
      have eq : ({p,q,p,t}:Finset _)= {p,q,t}:=by ext;simp;tauto
      rw [eq] at card;have:=size p q t;omega
    · intro h;subst t
      have eq : ({p,q,s,p}:Finset _)= {p,q,s}:=by ext;simp;tauto
      rw [eq] at card;have:=size p q s;omega
  obtain ⟨n1,n2,n3,n4⟩:=noeq four
  obtain ⟨i,ori⟩:=orient_primitive a b cop low
  let d:=direction (R n) i
  obtain ⟨_,_,_,_,⟨u,v,_,ux,uy,vx,vy⟩,mid,_⟩:=shape
  have al : aligned d x z.q=true ∧ aligned d z.r z.s=true:=by
    rcases ori with eq|eq <;> constructor <;> apply decide_eq_true <;>
      simp only [d,eq,ux,uy,vx,vy] <;> ring
  have old (p q : ThirdLayer.Site) (h : aligned d p q=true) : (model E).heavy p q=true:=
    List.any_eq_true.mpr ⟨d,List.get_mem ..,h⟩
  have line := lattice_axis_eq i x z.q n1.symm al.1
  have line' := lattice_axis_eq i z.r z.s n2.symm al.2
  refine ⟨n1,n2,old _ _ al.1,old _ _ al.2,line.trans ((congrArg (PopulationTransfer.commonAxis i) ?_).trans line'.symm),n3,n4⟩
  unfold LightTrapezoid.centerX LightTrapezoid.centerY at mid
  rcases ori with eq|eq <;> rw [eq] <;> dsimp only <;> first | linear_combination -mid | linear_combination mid

end
end NoFourCircle.SquareDeletion
