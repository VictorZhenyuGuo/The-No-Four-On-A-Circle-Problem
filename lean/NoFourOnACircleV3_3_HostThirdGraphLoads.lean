import NoFourOnACircleV3_3_HostThirdRaw

/-! # Exact graph-load readouts for host-restricted third weights -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale ThirdGraph FractionalClipping SecondGraph
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem degree_as_grid (D : Data) (S T : List ThirdLayer.Site)
    (v : (ThirdGraph.graph (R D.n) (historyOld (n:=D.n) S T)).Vertex) (gate : ThirdLayer.Site→Prop)
    (eq : ∀p : FirstLineGraph.Site D.n,v∈(ThirdGraph.graph (R D.n) (historyOld S T)).verticesOf p ↔ gate (coordinates p)) :
    FractionalClipping.degree (D.graphBase S T) (ThirdClipping.inc (ThirdGraph.graph (R D.n) (historyOld S T))) (D.graphRaw S T) v=
      FractionalClipping.total (grid D.n).toList (fun z=>if gate z then D.masked S T z else 0) := by
  let f:=fun x : ThirdLayer.Site=>if gate x then D.masked S T x else 0
  let B:=D.graphBase S T;let G:=ThirdGraph.graph (R D.n) (historyOld (n:=D.n) S T)
  have term (x : FirstLineGraph.Site D.n) :
      (if ThirdClipping.inc G x v then D.graphRaw S T x else 0)=f (coordinates x):=by
    by_cases a:v∈G.verticesOf x
    · simp [ThirdClipping.inc,a,f,(eq x).mp a,Data.graphRaw]
    · have ng : ¬gate (coordinates x):=fun h=>a ((eq x).mpr h)
      simp [ThirdClipping.inc,a,f,ng]
  have full (x : FirstLineGraph.Site D.n) (hx : x∉B.toFinset) : f (coordinates x)=0:=by
    have z : D.graphRaw S T x=0 := by simpa [B,Data.graphBase] using hx
    unfold f;split
    · exact z
    · rfl
  have image : Finset.univ.image (@coordinates D.n)=grid D.n:=by
    ext x;constructor
    · rintro hx;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx;exact square_coords_mem p
    · intro hx;obtain ⟨p,rfl⟩:=coords_cover hx;exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  change (B.map (fun x=>if ThirdClipping.inc G x v then D.graphRaw S T x else 0)).sum=((grid D.n).toList.map f).sum
  simp_rw [term]
  rw [←List.sum_toFinset _ (graph_base_nodup D S T),←List.sum_toFinset _ (grid D.n).nodup_toList,Finset.toList_toFinset,←image,
    Finset.sum_image (coordinates_injective D.n).injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>full x hx)

theorem masked_total (D : Data) (S T : List Site) (gate : Site→Prop) :
    total (grid D.n).toList (fun z=>if gate z then D.masked S T z else 0)=
      total D.sites (fun z=>if gate z then D.actual S T z else 0) := by
  unfold total
  rw [←List.sum_toFinset _ (grid D.n).nodup_toList,Finset.toList_toFinset,
    ←List.sum_toFinset _ (sites_nodup D)]
  trans ∑z∈D.sites.toFinset,if gate z then D.masked S T z else 0
  · symm
    apply Finset.sum_subset (fun z hz=>site_grid D (List.mem_toFinset.mp hz))
    intro z _ no
    have miss : z∉D.sites := fun h=>no (List.mem_toFinset.mpr h)
    simp [Data.masked,miss]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [Data.masked,if_pos (List.mem_toFinset.mp hz)]

def Data.graphDegree (D : Data) (S T : List Site) (v : (physicalGraph (n:=D.n) S T).Vertex) : ℚ :=
  degree (D.graphBase S T) (ThirdClipping.inc (physicalGraph S T)) (D.graphRaw S T) v

theorem axis_degree (D : Data) (S T : List Site) (h : History D.n D.model S T)
    (v : (physicalGraph (n:=D.n) S T).Vertex) (i : Dir (R D.n)) (s : ℤ)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.axis i s) :
    D.graphDegree S T v=axisLoad D.model.heavy S T D.sites (D.raw S T) (axisOfLabel i s) := by
  have q := degree_as_grid D S T v (fun z=>requiresAxis D.model.heavy (S++T) z (axisOfLabel i s)) (by
    intro p;rw [ThirdGraph.incident,addr];exact requires D.model rfl S T h p i s)
  exact q.trans (masked_total D S T _)

theorem line_degree (D : Data) (S T : List Site)
    (v : (physicalGraph (n:=D.n) S T).Vertex) (i : Dir (R D.n)) (p : FirstLineGraph.Site D.n)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.line i (FirstLineGraph.intercept (direction (R D.n) i) p)) :
    D.graphDegree S T v=total (D.model.line (direction (R D.n) i) (coordinates p)) (D.actual S T) := by
  let d:=direction (R D.n) i
  have eq:=degree_as_grid D S T v (fun q=>aligned d (coordinates p) q=true) (by
    intro x;rw [ThirdGraph.incident,addr];exact (touches_line _ x i _).trans (eq_comm.trans (alignment d p x).symm))
  apply (eq.trans (masked_total D S T _)).trans
  unfold total Model.line
  change _=((D.sites.filter (aligned d (coordinates p))).map (D.actual S T)).sum
  generalize D.sites=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:aligned d (coordinates p) x <;> simp [h,ih]
theorem private_degree (D : Data) (S T : List ThirdLayer.Site)
    (v : (physicalGraph (n:=D.n) S T).Vertex) (i : Dir (R D.n)) (t : Bool) (p : FirstLineGraph.Site D.n)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.privateAxis i t p) :
    D.graphDegree S T v≤max 0 (D.graphRaw S T p) := by
  let G:=physicalGraph (n:=D.n) S T
  have only (x : FirstLineGraph.Site D.n) (mem : v∈G.verticesOf x) : x=p:=by
    have hit:=(ThirdGraph.incident (historyOld S T) v x).mp mem;rw [addr] at hit
    exact touches_private _ _ _ i t hit
  unfold Data.graphDegree FractionalClipping.degree FractionalClipping.total
  rw [←List.sum_toFinset _ (graph_base_nodup D S T)]
  calc
    _≤∑x∈(D.graphBase S T).toFinset,if x=p then max 0 (D.graphRaw S T p) else 0:=by
      apply Finset.sum_le_sum;intro x _
      change (if decide (v∈G.verticesOf x) then D.graphRaw S T x else 0)≤_
      by_cases yes : v∈G.verticesOf x
      · have eq:=only x yes;subst x;simp only [yes,decide_true,if_true];exact le_max_right ..
      · simp only [yes,decide_false,Bool.false_eq_true,if_false];split <;> first | exact le_max_left .. | rfl
    _≤_:=by rw [Finset.sum_ite_eq'];split <;> first | rfl | exact le_max_left ..


end
end NoFourCircle.HostThird
