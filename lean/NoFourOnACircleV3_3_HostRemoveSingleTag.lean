import NoFourOnACircleV3_3_HostUnforcedRead

/-! # A prescribed partner removes one trial factor even on a nonregular reference table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem response_remove_one (m : Model) (d p v : Site) (tag : Bool) (r : LineRecords.Record Site)
    (ne : v≠p) (hit : hasSite tag r v) :
    m.response d p r true none=(1-m.occupancy (ProbeGraph.axisOf p v))*m.response d p r true (some tag):=by
  rw [response_factors,response_factors]
  cases r with
  | empty=>cases tag <;> simp [hasSite,unpackRecord] at hit
  | first u=>cases tag <;> simp [hasSite,unpackRecord] at hit
             subst u;simp [trialAxes,taggedOccurrence,ne];ring
  | second u=>cases tag <;> simp [hasSite,unpackRecord] at hit
              subst u;simp [trialAxes,taggedOccurrence,ne];ring
  | both u w=>
      cases tag <;> simp [hasSite,unpackRecord] at hit
      · subst u;by_cases h:w=p <;> simp [trialAxes,taggedOccurrence,ne,h] <;> ring
      · subst w;by_cases h:u=p <;> simp [trialAxes,taggedOccurrence,ne,h] <;> ring

private theorem product_list (L : List ℚ) : Nibble.product L=L.prod:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp [Nibble.product,ih]

theorem drop_unlabelled {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (p₀ v : Site) (i : Index r) (tag : Bool)
    (ne : v≠p₀) (hit : hasSite tag (readLine F p₀ i) v) (D : List (Index r)) (incl : i∈D) (nd : D.Nodup) :
    policyProduct m F p₀ D (fun _=>none)=(1-m.occupancy (ProbeGraph.axisOf p₀ v))*policyProduct m F p₀ D (compulsory i tag):=by
  let g:=1-m.occupancy (ProbeGraph.axisOf p₀ v)
  let w (j : Index r) (c : Option Bool):=m.response (direction r j) p₀ (readLine F p₀ j) true c
  have one (j) : w j none=(if j=i then g else 1)*w j (compulsory i tag j):=by
    by_cases eq:j=i
    · subst j;simpa only [if_pos rfl,compulsory] using response_remove_one m (direction r i) p₀ v tag (readLine F p₀ i) ne hit
    · simp [compulsory,eq]
  unfold policyProduct;simp only [product_list]
  rw [←List.prod_toFinset (fun j=>w j none) nd,←List.prod_toFinset (fun j=>w j (compulsory i tag j)) nd]
  simp_rw [one];rw [Finset.prod_mul_distrib,Finset.prod_ite_eq_of_mem' D.toFinset i (fun _=>g) (List.mem_toFinset.mpr incl)]

theorem entry_has_site {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (i : Index r) (h : key x i∈merged p q U V) (tag : Bool)
    (u : carrier n host p q U (key x i)) (yes : hasLabel tag (F ⟨_,h⟩) u) : hasSite tag (readLine F x i) (loc u.val):=by
  rw [readLine,dif_pos h]
  let k : Slots p q U V:=⟨key x i,h⟩
  cases tag
  · change (F k).1=some u at yes;cases hy:(F k).2 <;> simp [hasSite,unpackRecord,siteRecord,yes,hy,k] at *
  · change (F k).2=some u at yes;cases hy:(F k).1 <;> simp [hasSite,unpackRecord,siteRecord,yes,hy,k] at *

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
