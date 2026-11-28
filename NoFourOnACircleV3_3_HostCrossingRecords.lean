import NoFourOnACircleV3_3_HostPhysicalRecords
import NoFourOnACircleV3_3_HostRecordWitnesses

/-! # Actual residual contributed by two selected marks at a line intersection -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def markedSites {n host} {r : Demand n host} (tag : Bool) (u : Entry r) := if tag then points u.2 else points u.1

def desired {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) := needed r (fun i=>((r i).first,(r i).second))

theorem needed_iff {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) (x : ThirdLayer.Site) :
    x∈needed r u ↔ ∃i,∃p∈members (u i),loc p=x := by
  simp only [needed,Finset.mem_image,Finset.mem_union,List.mem_toFinset,totalFirst,totalSecond,patternBlocks,List.flatMap_map,List.mem_flatMap,
    Finset.mem_toList,Finset.mem_univ,true_and,block,members,List.mem_append]
  aesop

private theorem sign_keeps {n host d p} (r a : Option (line n host d p)) (survive : sign r a≠0) : ∀x∈points r,x∈points a := by
  cases r with
  | none => simp [points]
  | some x => cases a with
              | none => simp [sign] at survive
              | some y => by_cases eq : x=y
                          · subst y;exact fun _ h=>h
                          · simp [sign,eq] at survive

theorem all_pinned {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) (kept : coefficient r u≠0) :
    desired r⊆needed r u := by
  intro x hx;obtain ⟨i,p,hp,e⟩:=(needed_iff r _ x).mp hx
  have h : ∀j∈(Finset.univ : Finset ι),coeff (r j) (u j)≠0:=Finset.prod_ne_zero_iff.mp kept
  have a:=mul_ne_zero_iff.mp (h i (Finset.mem_univ _))
  apply (needed_iff r u x).mpr;refine ⟨i,p,?_,e⟩
  rcases List.mem_append.mp hp with f|s
  · exact List.mem_append_left _ (sign_keeps _ _ a.1 _ f)
  · exact List.mem_append_right _ (sign_keeps _ _ a.2 _ s)

private theorem things (n : ℕ) (host : Finset GridPoint) (d p e q : GridPoint) (det : d.x*e.y-d.y*e.x≠0) :
    ((line n host d p)∩(line n host e q)).card≤1 := by
  apply Finset.card_le_one_iff.mpr;intro x y hx hy
  obtain ⟨a,b⟩:=Finset.mem_inter.mp hx;obtain ⟨f,g⟩:=Finset.mem_inter.mp hy
  exact line_intersection_unique (d:=d) (e:=e) (p:=p) (q:=q) det
    ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp a)).2.1 ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp f)).2.1
    ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp b)).2.1 ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp g)).2.1

def meet {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (i j : ι) (a b : Bool) :=
  (Finset.univ : Finset (∀k,Entry (r k))).filter (fun u=>coefficient r u≠0 ∧ ¬regular r u ∧
    ∃p,p∈markedSites a (u i) ∧ p∈markedSites b (u j))

private theorem signed_small {ι : Type*} [DecidableEq ι] (x y : Option ι) : |sign x y|≤1 := by
  cases x <;> cases y <;> simp only [sign] <;> first | (split_ifs <;> norm_num) | norm_num

theorem coefficient_bound {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) : |coefficient r u|≤1 := by
  rw [coefficient,Finset.abs_prod]
  apply (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>show |coeff (r i) (u i)|≤1 by
    rw [coeff,abs_mul];exact (mul_le_mul (signed_small _ _) (signed_small _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))).trans_eq
  simp

/-- This is a sub-sum of the actual signed irregular residual, not a count in
an auxiliary experiment. Either label may be chosen on either line. Other
line marks, including all the missing alternatives, are summed out. -/
theorem actual_crossing {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (i j : ι) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0)
    (fresh : ∀p∈line n host (r i).d (r i).p∩line n host (r j).d (r j).p,loc p∉desired r)
    (a0 : 0≤E.α) (a1 : E.α≤1) (order : (desired r).card+1≤(B n)^10001) :
    |∑u∈meet r i j a b,coefficient r u*trueEntry E r u|≤
      (4:ℚ)^Fintype.card ι*(4*(2*SecondGraph.W E.H/(n:ℚ))^((desired r).card+1)) := by
  let T:=desired r
  let ℓ:=line n host (r i).d (r i).p∩line n host (r j).d (r j).p
  let W:=ℓ.image (fun z=>({loc z}:Finset ThirdLayer.Site))
  have cnt : W.card≤1:=(Finset.card_image_le).trans (things n host _ _ _ _ det)
  have order' (w) (hw : w∈W) : (T∪w).card=T.card+1 := by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hw
    rw [Finset.union_singleton,Finset.card_insert_of_notMem (fresh p hp)]
  have contains {s : Demand n host} {u : Entry s} {tag z} (h : z∈markedSites tag u) : z∈line n host s.d s.p ∧ z∈members u := by
    have lies (v : Option (line n host s.d s.p)) (g : z∈points v) : z∈line n host s.d s.p :=by obtain ⟨p,_,rfl⟩:=List.mem_map.mp g;exact p.property
    cases tag with
    | false => exact ⟨lies _ h,List.mem_append_left _ h⟩
    | true => exact ⟨lies _ h,List.mem_append_right _ h⟩
  let U:=meet r i j a b
  let M:=4*(2*SecondGraph.W E.H/(n:ℚ))^(T.card+1)
  have m0 : 0≤M := by
    have hH : 0≤E.H:=by linarith [E.width]
    dsimp only [M,SecondGraph.W];positivity
  have one (s : ι→Bool×Bool) : |∑u∈U.filter (fun u=>stamp r u=s),coefficient r u*trueEntry E r u|≤M := by
    let V:=U.filter (fun u=>stamp r u=s)
    have inU (u) (hu : u∈V) := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
    have phys:=physical_record_witness E r hd V s (fun u hu=>(Finset.mem_filter.mp hu).2) T
      (fun u hu=>all_pinned r u (inU u hu).2.1) W (fun u hu=>by
        obtain ⟨p,f,g⟩:=(inU u hu).2.2.2
        have ins : p∈ℓ:=Finset.mem_inter.mpr ⟨(contains f).1,(contains g).1⟩
        exact ⟨{loc p},Finset.mem_image_of_mem _ ins,Finset.singleton_subset_iff.mpr ((needed_iff r u _).mpr ⟨i,p,(contains f).2,rfl⟩)⟩)
      (coefficient r) 1 zero_le_one (fun u _=>coefficient_bound r u) a0 a1 (fun w hw=>(order' w hw).le.trans order)
    apply phys.trans
    simp only [one_mul]
    calc
      _ = ∑_w∈W,M := Finset.sum_congr rfl (fun w hw=>by rw [order' w hw])
      _ ≤ M := by simp only [Finset.sum_const,nsmul_eq_mul];exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt : (W.card:ℚ)≤1) m0).trans_eq (one_mul _)
  have eq:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.univ) (g:=stamp r) (fun _ _=>Finset.mem_univ _) (fun u=>coefficient r u*trueEntry E r u)
  rw [←eq];apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum (fun s _=>one s)).trans_eq (by simp [M,T,Fintype.card_prod])

end
end NoFourCircle.HostFrozenLine
