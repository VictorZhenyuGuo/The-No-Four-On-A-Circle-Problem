import NoFourOnACircleV3_3_HostFrozenTable
import NoFourOnACircleV3_3_HostTransfer

/-! # The physical one- and two-point entries of a complete line record -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance JointPattern.Grid FirstSource TwoColourPopulation PaperScale
open SecondGeometry LineRecordTransfer PaperPattern RowConditional FirstDirections HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem directions_apart {r d f} (a : d∈dirs r) (b : f∈dirs r) (ne : d≠f) : d.x*f.y-d.y*f.x≠0 := by
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp a
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp b
  exact sub_ne_zero.mpr (FirstDirections.nonparallel (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)
    (fun eq=>ne (congrArg point eq)))

theorem physical_kernel {n r : ℕ} (host : Finset GridPoint) (H : ℚ) (rp : 1≤r) (d p : GridPoint) (hd : d∈dirs r)
    (u v : line n host d p) (ne : u≠v) : pairKernel n host H u v=K n host H d u v := by
  have neq : u.val≠v.val:=fun z=>ne (Subtype.ext z)
  have gu : u.val ∈ squarePoints n := ((HostKernel.mem_line n host d p u.val).mp (List.mem_toFinset.mp u.property)).1
  have along (q : line n host d p) : parallel d p q.val := ((HostKernel.mem_line n host d p q.val).mp (List.mem_toFinset.mp q.property)).2.1
  have hit : parallel d v.val u.val := by have a:=along u;have b:=along v;unfold parallel at *;linarith only [a,b]
  by_cases sp : ∃e : Dir,d=dir e
  · rw [K,if_pos sp];obtain ⟨e,rfl⟩:=sp
    exact special_pair _ _ _ _ _ (List.mem_toFinset.mpr gu) neq e hit
  · rw [K,if_neg sp];apply ordinary_pair;intro e eq;apply neq
    apply line_intersection_unique (d:=d) (e:=dir e) (p:=v.val) (q:=v.val)
      (directions_apart hd (dirs_special rp e) (fun z=>sp ⟨e,z⟩)) hit (by simp [parallel]) eq (by simp [parallel])

private theorem unscale {x y δ : ℚ} {n k : ℕ} (nn : 0<n) (h : ((|(n:ℚ)^k*x-y|:ℚ):ℝ)≤δ) :
    |x-y/(n:ℚ)^k|≤δ/(n:ℚ)^k := by
  have hn : (0:ℚ)<n:=by exact_mod_cast nn
  have g : |(n:ℚ)^k*x-y|≤δ:=by exact_mod_cast h
  have eq : (n:ℚ)^k*(x-y/(n:ℚ)^k)=(n:ℚ)^k*x-y := by rw [mul_sub];field_simp
  rw [←eq,abs_mul,abs_of_nonneg (pow_nonneg hn.le _)] at g
  exact (le_div_iff₀ (pow_pos hn _)).mpr (by linarith only [g])

private theorem with_cap {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (δ : ℚ)
    (cap : envelope n E.H 2≤(δ:ℝ)) (rank : 2≤R n) (I Q : List GridPoint) (ni : I.Nodup) (nq : Q.Nodup)
    (len : I.length+Q.length≤2) (legal : PaperCompatible n (R n) I.toFinset Q.toFinset)
    (insideI : ∀ p ∈ I, p ∈ host) (insideQ : ∀ p ∈ Q, p ∈ host) :
    |E.prob I Q-(E.α^I.length*E.β^Q.length*HostAverage.kernels n host E.H I Q)/(n:ℚ)^(I.length+Q.length)| ≤
      δ/(n:ℚ)^(I.length+Q.length) := by
  have z:=law I Q ni nq (len.trans rank)
  rw [if_pos ⟨legal,insideI,insideQ⟩] at z
  apply unscale E.positive
  exact z.trans ((envelope_mono n (by exact_mod_cast E.width) len).trans cap)

theorem physical_entries {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (δ : ℚ)
    (cap : envelope n E.H 2≤(δ:ℝ)) (rank : 2≤R n) (d p : GridPoint) (hd : d∈dirs (R n)) :
    (∀u : line n host d p,|(∑j,recordTable E d p (some u) j)-E.α/n|≤δ/n) ∧
    (∀u : line n host d p,|(∑i,recordTable E d p i (some u))-E.β/n|≤δ/n) ∧
    (∀u v : line n host d p,u≠v→|recordTable E d p (some u) (some v)-(E.α/n)*(E.β/n)*K n host E.H d u v|≤δ/(n:ℚ)^2) ∧
    (∀u : line n host d p,recordTable E d p (some u) (some u)=0) := by
  have sat:=table_cylinders E d p hd
  have on (u : line n host d p) : u.val ∈ squarePoints n :=
    ((HostKernel.mem_line n host d p u.val).mp (List.mem_toFinset.mp u.property)).1
  have allowed (u : line n host d p) : u.val ∈ host :=
    ((HostKernel.mem_line n host d p u.val).mp (List.mem_toFinset.mp u.property)).2.2
  have legal (u : line n host d p) : compatible n (directions (R n)) {u.val} := by
    refine ⟨Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (on u)),?_⟩
    intro a ha b hb ne;exact (ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have vac : compatible n (directions (R n)) ∅ :=by simp [compatible]
  have ds (e : Dir) : dir e∈directions (R n):=List.mem_toFinset.mpr (dirs_special E.window.positiveR e)
  refine ⟨?_,?_,?_,?_⟩
  · intro u;rw [sat.1]
    have ok : PaperCompatible n (R n) {u.val} ∅:=⟨Finset.disjoint_empty_right _,legal u,vac,by simp [distinctChords]⟩
    have a:=with_cap E law δ cap rank [u.val] [] (by simp) (by simp) (by simp) (by simpa using ok) (by simpa using allowed u) (by simp)
    simpa [show HostAverage.kernels n host E.H [u.val] []=1 from rfl] using a
  · intro v;rw [sat.2.1]
    have ok : PaperCompatible n (R n) ∅ {v.val}:=⟨Finset.disjoint_empty_left _,vac,legal v,by simp [distinctChords]⟩
    have a:=with_cap E law δ cap rank [] [v.val] (by simp) (by simp) (by simp) (by simpa using ok) (by simp) (by simpa using allowed v)
    have kr:=single_column_grid n host E.H (directions (R n)) [] v.val ds (by simpa using vac)
    simpa [kr] using a
  · intro u v uv;rw [sat.2.2]
    have ok:=singletons_compatible (r:=R n) u.val v.val (on u) (on v) (fun h=>uv (Subtype.ext h))
    have a:=with_cap E law δ cap rank [u.val] [v.val] (by simp) (by simp) (by simp) (by simpa using ok) (by simpa using allowed u) (by simpa using allowed v)
    have kr:=single_column_grid n host E.H (directions (R n)) [u.val] v.val ds (by simpa using legal u)
    simp only [List.length_cons,List.length_nil,Nat.zero_add,pow_one,kr,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton,physical_kernel host E.H E.window.positiveR d p hd u v uv] at a
    convert a using 1;ring_nf
  · intro u;rw [sat.2.2];apply HostPopulation.incompatible_zero E
    intro ok;exact Finset.disjoint_left.mp ok.1.1 (by simp) (by simp : u.val∈[u.val].toFinset)

end
end NoFourCircle.HostFrozenLine
