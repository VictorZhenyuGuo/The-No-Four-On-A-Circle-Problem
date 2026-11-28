import NoFourOnACircleV3_2_ZeroReadouts

/-! # The total error budget over the feasible records on a heavy line -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

theorem record_scales {n : ℕ} (L : Finset GridPoint) (hn : 0<n) (count : L.card≤n) :
    (∑v : Option L×Option L,(1/(n:ℚ))^recordSize (siteRecord v))≤4:=by
  have shape (a b : Option L) : recordSize (siteRecord (a,b))=a.toList.length+b.toList.length:=by cases a <;> cases b <;> rfl
  have hin : (0:ℚ)<n:=by exact_mod_cast hn
  have ratio : (L.card:ℚ)/(n:ℚ)≤1:=(div_le_one hin).mpr (by exact_mod_cast count)
  rw [Fintype.sum_prod_type]
  simp_rw [shape,pow_add,←Finset.mul_sum,←Finset.sum_mul,Fintype.sum_option]
  simp only [Option.toList_none,Option.toList_some,List.length_nil,List.length_cons,Nat.zero_add,pow_zero,pow_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  have nn : 0≤(L.card:ℚ)/(n:ℚ):=by positivity
  rw [show (L.card:ℚ)*(1/(n:ℚ))=(L.card:ℚ)/n by ring]
  nlinarith only [ratio,nn,mul_nonneg (sub_nonneg.mpr ratio) (by linarith only [nn] : 0≤3+(L.card:ℚ)/n)]

theorem line_decode {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (o : E.population.Ω) :
    let X:=asExperiment E;let b:=direction (R n) i
    siteRecord (observed E (point b) (point p) o)=actualRecord b p (X.first o) (X.second o):=by
  intro X b
  have mem : key p i∈merged p p {i} ∅:=by simp [merged,face]
  have convertRoot (z : Site) (same : z=p) :
      siteRecord (observed E (point b) (point z) o)=actualRecord b p (X.first o) (X.second o) →
      siteRecord (observed E (point b) (point p) o)=actualRecord b p (X.first o) (X.second o):=by subst z;exact id
  exact convertRoot (pivot p p {i} (key p i)) (by simp [pivot]) (observed_table_record E p p p {i} ∅ i mem o)

theorem table_feasibility {n : ℕ} (b p : Site) (v : Option (line n (point b) (point p))×Option (line n (point b) (point p))) :
    (∀u,v.1=some u→v.2≠some u) →
    supportedRecord ((grid n).filter (fun z=>aligned b p z=true)) (siteRecord v) ∧ distinctRecord (siteRecord v):=by
  intro dis
  have place (z : line n (point b) (point p)) : loc z.val∈(grid n).filter (fun x=>aligned b p x=true):=by
    obtain ⟨g,a⟩:=List.mem_filter.mp (List.mem_toFinset.mp z.prop)
    obtain ⟨j,eq⟩:=(board_label n z.val).mp g
    let t : Fin n×Fin n:=finProdFinEquiv.symm j
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t.1.val,Finset.mem_range.mpr t.1.isLt,congrArg (fun x=> (loc x).1) eq⟩,
      Finset.mem_image.mpr ⟨t.2.val,Finset.mem_range.mpr t.2.isLt,congrArg (fun x=> (loc x).2) eq⟩⟩,a⟩
  rcases v with ⟨a,t⟩;cases a <;> cases t <;> simp_all [siteRecord,supportedRecord,distinctRecord,unpackRecord]
  rename_i x y
  intro eq;apply dis;exact Subtype.ext (congrArg point eq)

theorem observed_distinct {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (o : E.population.Ω) :
    let d:=point (direction (R n) i);let t:=observed E d (point p) o
    ∀u,t.1=some u→t.2≠some u:=by
  intro d t u old new
  have hd : d∈dirs (R n):=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have v:=observed_hits E d (point p) hd o u
  have h:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support o
  exact Finset.disjoint_left.mp h.1 (List.mem_toFinset.mpr (v.1.mp old)) (List.mem_toFinset.mpr (v.2.mp new))

end
end NoFourCircle.ThirdLayer.MergedRootLines
