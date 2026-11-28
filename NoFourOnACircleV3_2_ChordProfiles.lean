import NoFourOnACircleV3_2_AlignmentResidual

/-! # Four-endpoint equality with any nonempty set of free endpoint slots -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Corner:=Bool×Bool

def axisRelation (x : Corner→GridPoint) : Prop :=
  ProbeGraph.axisOf (loc (x (false,false))) (loc (x (false,true)))=ProbeGraph.axisOf (loc (x (true,false))) (loc (x (true,true)))

private theorem recover_either {x y u v : GridPoint} (e : ProbeGraph.axisOf (loc x) (loc y)=ProbeGraph.axisOf (loc u) (loc v)) :
    (x=u→y=v) ∧ (y=v→x=u) := by
  constructor
  · rintro rfl;exact congrArg point (ProbeGraph.opposite_unique e)
  · rintro rfl
    exact congrArg point (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric ..).trans (e.trans (ProbeGraph.axis_symmetric ..))))

theorem missing_corner {x y : Corner→GridPoint} (ax : axisRelation x) (ay : axisRelation y) (k : Corner)
    (others : ∀s,s≠k→x s=y s) : x=y := by
  funext s;by_cases hk : s=k
  · subst s;rcases k with ⟨r,c⟩;unfold axisRelation at *
    cases r <;> cases c
    · have other := ay
      rw [←others (true,false) (by decide),←others (true,true) (by decide)] at other
      exact (recover_either (ax.trans other.symm)).2 (others _ (by decide))
    · have other := ay
      rw [←others (true,false) (by decide),←others (true,true) (by decide)] at other
      exact (recover_either (ax.trans other.symm)).1 (others _ (by decide))
    · have other := ay
      rw [←others (false,false) (by decide),←others (false,true) (by decide)] at other
      exact (recover_either (ax.symm.trans other)).2 (others _ (by decide))
    · have other := ay
      rw [←others (false,false) (by decide),←others (false,true) (by decide)] at other
      exact (recover_either (ax.symm.trans other)).1 (others _ (by decide))
  · exact others _ hk

def cornerLine {ι : Type*} {n} (r : ι→Demand n) (i j : ι) (k : Corner) :=
  let q:=r (if k.1 then j else i)
  line n q.d q.p

def cornerPool {ι : Type*} {n} (r : ι→Demand n) (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) (k : Corner) :=
  if k∈holes then cornerLine r i j k else {fixed k}

def profileChoices {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) :=
  (Fintype.piFinset (cornerPool r i j holes fixed)).filter (fun x=>axisRelation x ∧
    Function.Injective x ∧ Disjoint (desired r) (holes.image (fun k=>loc (x k))))

/-- Even when three of the endpoints already belong to the frozen record,
the last free endpoint is uniquely determined. -/
theorem profile_count {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (holes : Finset Corner) (fixed : Corner→GridPoint) (non : holes.Nonempty) :
    (profileChoices r i j holes fixed).card≤n^(holes.card-1) := by
  obtain ⟨k,hk⟩:=non
  let pool:=cornerPool r i j holes fixed
  let origin : GridPoint:=⟨0,0⟩
  let cells (s : Corner):=if s=k then ({origin}:Finset GridPoint) else pool s
  let proj (x : Corner→GridPoint) s:=if s=k then origin else x s
  have count : (profileChoices r i j holes fixed).card≤(Fintype.piFinset cells).card:=by
    apply Finset.card_le_card_of_injOn proj
    · intro x hx;apply Fintype.mem_piFinset.mpr;intro s
      by_cases ss : s=k
      · simp [proj,cells,ss]
      · simpa only [proj,cells,if_neg ss] using (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 s)
    · intro x hx y hy eq
      apply missing_corner (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 k
      intro s hs;simpa [proj,hs] using congrFun eq s
  apply count.trans;rw [Fintype.card_piFinset]
  have per s : (cells s).card ≤ if s∈holes.erase k then n else 1:=by
    by_cases eq : s=k
    · subst s;simp [cells]
    by_cases h : s∈holes
    · simp only [cells,if_neg eq,pool,cornerPool,Finset.mem_erase,ne_eq,eq,not_false_eq_true,true_and,h,if_true]
      exact (List.toFinset_card_le _).trans (line_choice_count _ _ (nz _))
    · simp [cells,eq,pool,cornerPool,h]
  apply (Finset.prod_le_prod' (fun s (_:s∈(Finset.univ:Finset Corner))=>per s)).trans_eq
  rw [←Finset.prod_filter,Finset.prod_const,show (Finset.univ.filter (fun s=>s∈holes.erase k))=holes.erase k by ext s;simp,Finset.card_erase_of_mem hk]

def profileTerms {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) :=
  Finset.univ.filter (fun u : ∀k,Entry (r k)=>coefficient r u≠0 ∧ ¬regular r u ∧
    ∃x∈profileChoices r i j holes fixed,∀s : Corner,x s∈markedSites s.2 (u (if s.1 then j else i)))

/-- The full physical expansion, with every free/frozen endpoint profile of the
two disjoint chords. The geometric loss survives when just one endpoint varies. -/
theorem actual_chord_profile {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (hd : ∀k,(r k).d∈dirs (R n))
    (i j : ι) (holes : Finset Corner) (fixed : Corner→GridPoint) (non : holes.Nonempty)
    (a0 : 0≤E.α) (a1 : E.α≤1) (cap : (desired r).card+holes.card≤(B n)^10001) :
    ∑u∈profileTerms r i j holes fixed,|coefficient r u*trueEntry E r u| ≤ (4:ℚ)^Fintype.card ι*(n:ℚ)^(holes.card-1)*
      (4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+holes.card)) := by
  let Z:=profileChoices r i j holes fixed;let U:=profileTerms r i j holes fixed
  let free (x : Corner→GridPoint):=holes.image (fun k=>loc (x k))
  let W:=Z.image free
  have count : W.card≤n^(holes.card-1):=Finset.card_image_le.trans (profile_count r i j (fun k=>dirs_nonzero _ (hd k)) holes fixed non)
  have witness u (hu : u∈U) : ∃w∈W,w⊆needed r u:=by
    obtain ⟨x,hx,draw⟩:=(Finset.mem_filter.mp hu).2.2.2
    refine ⟨free x,Finset.mem_image_of_mem _ hx,?_⟩
    intro t ht;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp ht
    apply (needed_iff r u _).mpr
    refine ⟨if s.1 then j else i,x s,?_,rfl⟩
    have h:=draw s
    cases c : s.2 with
    | false => rw [c] at h;exact List.mem_append_left _ h
    | true => rw [c] at h;exact List.mem_append_right _ h
  have card w (hw : w∈W) : ((desired r)∪w).card=(desired r).card+holes.card:=by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hx).2.2.2]
    exact congrArg (_+·) (Finset.card_image_of_injective _ (fun a b eq=>(Finset.mem_filter.mp hx).2.2.1 (congrArg point eq)))
  apply (full_witness_sum E r hd U W (fun u hu=>(Finset.mem_filter.mp hu).2.1) witness card a0 a1 cap).trans
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by positivity))
  have hH : 0≤E.H:=by linarith [E.width]
  unfold SecondGraph.W;positivity

end
end NoFourCircle.FrozenLine
