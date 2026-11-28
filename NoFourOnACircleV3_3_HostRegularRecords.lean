import NoFourOnACircleV3_3_HostJointRecords

/-! # The regular summands of the comparison with independent line records -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale HostRegularDensity SecondGeometry
open PaperPattern JointPattern.Grid ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def regular {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  let bs:=patternBlocks r u
  (totalFirst bs).Nodup ∧ (totalSecond bs).Nodup ∧ PaperCompatible n (R n) (totalFirst bs).toFinset (totalSecond bs).toFinset ∧
    bs.Pairwise (separated n)

def arity {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  (totalFirst (patternBlocks r u)).length+(totalSecond (patternBlocks r u)).length

private theorem block_leading {n host} (r : Demand n host) (u : Entry r) (H α β : ℚ) (rp : 1≤R n) (hd : r.d∈dirs (R n))
    (diff : ∀x,u.1=some x→u.2≠some x) :
    HostRegularDensity.density n host H (α/n) (β/n) (block u).first (block u).second = atom α β H u.1 u.2 := by
  have sp (e) : dir e∈directions (R n):=List.mem_toFinset.mpr (dirs_special rp e)
  rcases u with ⟨x,y⟩
  cases x with
  | none =>
    cases y with
    | none => simp [HostRegularDensity.density,block,points,atom,show HostAverage.kernels n host H [] []=1 from rfl]
    | some y =>
      have kr:=single_column_grid n host H (directions (R n)) [] y.val sp (by simp [compatible])
      simp [HostRegularDensity.density,block,points,atom,kr]
  | some x =>
    cases y with
    | none => simp [HostRegularDensity.density,block,points,atom,show HostAverage.kernels n host H [x.val] []=1 from rfl]
    | some y =>
      have neq : x≠y := fun eq=>diff x rfl (congrArg some eq.symm)
      have ok : compatible n (directions (R n)) {x.val}:=by
        refine ⟨Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr ((HostKernel.mem_line n host r.d r.p x.val).mp (List.mem_toFinset.mp x.property)).1),?_⟩
        intro a ha b hb ne;exact (ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
      have kr:=single_column_grid n host H (directions (R n)) [x.val] y.val sp (by simpa using ok)
      simp [HostRegularDensity.density,block,points,atom,kr,physical_kernel host H rp r.d r.p hd x y neq]

theorem dimension {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :
    arity r u=∑i,size (u i).1 (u i).2 := by
  let f:=fun i=>block (u i)
  have go (l : List ι) : (totalFirst (l.map f)).length+(totalSecond (l.map f)).length=(l.map (fun i=>size (u i).1 (u i).2)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [totalFirst,totalSecond,List.map_cons,List.flatMap_cons,List.length_append,List.sum_cons] at ih ⊢
      have cnt : (f i).first.length+(f i).second.length=size (u i).1 (u i).2:=by simp [f,block,points,size]
      omega
  change (totalFirst (Finset.univ.toList.map f)).length+(totalSecond (Finset.univ.toList.map f)).length=_
  rw [go];symm;simpa only [Finset.toList_toFinset] using List.sum_toFinset (fun i=>size (u i).1 (u i).2) (Finset.nodup_toList Finset.univ)

theorem regular_atom_product {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (u : ∀i,Entry (r i)) (reg : regular r u) :
    HostRegularDensity.density n host E.H (E.α/n) (E.β/n) (totalFirst (patternBlocks r u)) (totalSecond (patternBlocks r u))=
      ∏i,atom E.α E.β E.H (u i).1 (u i).2 := by
  let bs:=patternBlocks r u
  have leg:=reg.2.2.1
  have row (i : ι) : HostRegularDensity.density n host E.H (E.α/n) (E.β/n) (block (u i)).first (block (u i)).second=atom E.α E.β E.H (u i).1 (u i).2 := by
    apply block_leading _ _ _ _ _ E.window.positiveR (hd i)
    intro x f g
    have bi : block (u i)∈bs:=List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
    have inI : x.val∈(totalFirst bs).toFinset := by
      apply List.mem_toFinset.mpr;exact List.mem_flatMap.mpr ⟨block (u i),bi,by simp [block,points,f]⟩
    have inQ : x.val∈(totalSecond bs).toFinset := by
      apply List.mem_toFinset.mpr;exact List.mem_flatMap.mpr ⟨block (u i),bi,by simp [block,points,g]⟩
    exact Finset.disjoint_left.mp leg.1 inI inQ
  have toProd : (bs.map (fun b=>HostRegularDensity.density n host E.H (E.α/n) (E.β/n) b.first b.second)).prod=∏i,atom E.α E.β E.H (u i).1 (u i).2 := by
    simp only [bs,patternBlocks,List.map_map,Function.comp_def,row]
    symm;simpa only [Finset.toList_toFinset] using List.prod_toFinset (fun i=>atom E.α E.β E.H (u i).1 (u i).2) (Finset.nodup_toList Finset.univ)
  exact (regular_blocks n host E.H (E.α/n) (E.β/n) bs reg.2.2.2).trans toProd

theorem regular_entry {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (u : ∀i,Entry (r i)) (reg : regular r u)
    (k : ℕ) (rk : k≤R n) (small : arity r u≤k) (δ : ℚ) (cap : envelope n E.H k≤(δ:ℝ)) :
    |E.prob (totalFirst (patternBlocks r u)) (totalSecond (patternBlocks r u))-
      ∏i,atom E.α E.β E.H (u i).1 (u i).2|≤δ/(n:ℚ)^arity r u := by
  let bs:=patternBlocks r u
  let I:=totalFirst bs
  let Q:=totalSecond bs
  have leg:=reg.2.2.1
  have give:=law I Q reg.1 reg.2.1 (small.trans rk)
  have pins (side : Bool) : ∀ p ∈ (if side then Q else I), p ∈ host := by
    intro p hp
    have mark {r : Demand n host} (v : Option (line n host r.d r.p)) (hp : p ∈ points v) : p ∈ host := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ((HostKernel.mem_line n host r.d r.p x.val).mp (List.mem_toFinset.mp x.property)).2.2
    cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true,I,Q,HostRegularDensity.totalFirst,HostRegularDensity.totalSecond] at hp
    · obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact mark (u i).1 hp
    · obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact mark (u i).2 hp
  rw [if_pos ⟨leg,pins false,pins true⟩] at give
  have rel : ((|(n:ℚ)^arity r u*E.prob I Q-HostRegularDensity.density n host E.H E.α E.β I Q|:ℚ):ℝ)≤δ:=
    give.trans ((envelope_mono n (by exact_mod_cast E.width) small).trans cap)
  have realBound : |(n:ℚ)^arity r u*E.prob I Q-HostRegularDensity.density n host E.H E.α E.β I Q|≤δ := by exact_mod_cast rel
  have non : (0:ℚ)<n:=by exact_mod_cast E.positive
  have norm : (n:ℚ)^arity r u*HostRegularDensity.density n host E.H (E.α/n) (E.β/n) I Q=HostRegularDensity.density n host E.H E.α E.β I Q := by
    change (n:ℚ)^(I.length+Q.length)*_= _
    unfold HostRegularDensity.density;rw [pow_add,div_pow,div_pow];field_simp
  have ans : |E.prob I Q-HostRegularDensity.density n host E.H (E.α/n) (E.β/n) I Q|≤δ/(n:ℚ)^arity r u := by
    rw [←norm,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg non.le _)] at realBound
    exact (le_div_iff₀ (pow_pos non _)).mpr (by linarith only [realBound])
  change |E.prob _ _-HostRegularDensity.density n host E.H (E.α/n) (E.β/n) (totalFirst (patternBlocks r u)) (totalSecond (patternBlocks r u))|≤_ at ans
  rwa [regular_atom_product E r hd u reg] at ans

end
end NoFourCircle.HostFrozenLine
