import NoFourOnACircleV3_3_HostRecordExpansion

/-! # Joint physical and independent record expansions on an arbitrary family of lines -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale HostRegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

structure Demand (n : ℕ) (host : Finset GridPoint) where
  d : GridPoint
  p : GridPoint
  first : Option (line n host d p)
  second : Option (line n host d p)

abbrev Entry {n host} (r : Demand n host) := Option (line n host r.d r.p)×Option (line n host r.d r.p)

def coeff {n host} (r : Demand n host) (u : Entry r) := sign r.first u.1*sign r.second u.2

def points {n host d p} (x : Option (line n host d p)) := x.toList.map Subtype.val

def block {n host} {r : Demand n host} (u : Entry r) : Block := ⟨points u.1,points u.2⟩

def independent {n host} (r : Demand n host) (α β H : ℚ) := density α β H r.first r.second/(n:ℚ)^size r.first r.second

/-- The independent complete-record mass is the rectangular signed expansion,
including the formal diagonal on every line. -/
theorem independent_product {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (α β H : ℚ) (hp : 2<H) :
    (∏i,independent (r i) α β H)=∑u : ∀i,Entry (r i),(∏i,coeff (r i) (u i))*(∏i,atom α β H (u i).1 (u i).2) := by
  have one (i) : independent (r i) α β H=∑v : Entry (r i),coeff (r i) v*atom α β H v.1 v.2 := by
    rw [Fintype.sum_prod_type];exact (independent_one α β H hp _ _).symm
  simp_rw [one]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro u _;exact Finset.prod_mul_distrib

private theorem acc {ι : Type*} (f : ι→List GridPoint) (S : List GridPoint) (xs : List ι) :
    (xs.map (fun i=>occurs (f i) S)).prod = occurs (xs.flatMap f) S := by
  induction xs with
  | nil => simp [occurs]
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons]
    rw [ih];simp only [occurs,List.all_append]
    cases (f i).all (fun x=>decide (x∈S)) <;> cases (xs.flatMap f).all (fun x=>decide (x∈S)) <;> simp

def patternBlocks {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  (Finset.univ : Finset ι).toList.map (fun i=>block (u i))

def recordProb {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) :=
  ∑o : E.population.Ω,E.population.mass o*∏i,if (r i).first=(observed E (r i).d (r i).p o).1 ∧
    (r i).second=(observed E (r i).d (r i).p o).2 then (1:ℚ) else 0

/-- Inclusion-exclusion for all line records at a single outcome; other
history-dependent observables can be multiplied into either side. -/
theorem record_atom_expansion {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (heavy : ∀i,(r i).d∈dirs (R n)) (idx : E.population.Ω) :
    (∏i,if (r i).first=(observed E (r i).d (r i).p idx).1 ∧ (r i).second=(observed E (r i).d (r i).p idx).2 then (1:ℚ) else 0)=
      ∑u : ∀i,Entry (r i),(∏i,coeff (r i) (u i))*(occurs (totalFirst (patternBlocks r u)) (E.population.outcome idx).1*
        occurs (totalSecond (patternBlocks r u)) (E.population.outcome idx).2) := by
  let P:=E.population
  let obs i (o : P.Ω):=observed E (r i).d (r i).p o
  let picked i (o : P.Ω) (v : Entry (r i)):=occupancy (obs i o).1 v.1*occupancy (obs i o).2 v.2
  have localSum i o : (if (r i).first=(obs i o).1 ∧ (r i).second=(obs i o).2 then (1:ℚ) else 0)=
      ∑v : Entry (r i),coeff (r i) v*picked i o v := by
    rw [Fintype.sum_prod_type]
    have split (s : Option (line n host (r i).d (r i).p)) : (∑t,coeff (r i) (s,t)*picked i o (s,t))=
        (sign (r i).first s*occupancy (obs i o).1 s)*(∑t,sign (r i).second t*occupancy (obs i o).2 t) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro t _;dsimp only [coeff,picked];ring
    simp_rw [split,←Finset.sum_mul,actual_one]
    split_ifs <;> simp_all
  have first' i (o : P.Ω) (v : Option (line n host (r i).d (r i).p)) : occupancy (obs i o).1 v=occurs (points v) (P.outcome o).1 := by
    cases v with
    | none => rfl
    | some x => simp only [occupancy,obs,points,Option.toList_some,List.map_cons,List.map_nil,occurs,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq,(observed_hits E _ _ (heavy i) o x).1];rfl
  have second' i (o : P.Ω) (v : Option (line n host (r i).d (r i).p)) : occupancy (obs i o).2 v=occurs (points v) (P.outcome o).2 := by
    cases v with
    | none => rfl
    | some x => simp only [occupancy,obs,points,Option.toList_some,List.map_cons,List.map_nil,occurs,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq,(observed_hits E _ _ (heavy i) o x).2];rfl
  have all (o : P.Ω) (u : ∀i,Entry (r i)) : (∏i,picked i o (u i))=
      occurs (totalFirst (patternBlocks r u)) (P.outcome o).1*occurs (totalSecond (patternBlocks r u)) (P.outcome o).2 := by
    have via (f : ι→List GridPoint) (S : List GridPoint) : (∏i,occurs (f i) S)=occurs (Finset.univ.toList.flatMap f) S := by
      rw [←acc];simpa only [Finset.toList_toFinset] using List.prod_toFinset (fun i=>occurs (f i) S) (Finset.nodup_toList (Finset.univ : Finset ι))
    simp only [picked,first',second',Finset.prod_mul_distrib,via,patternBlocks,totalFirst,totalSecond,List.flatMap_map];rfl
  change (∏i,if (r i).first=(obs i idx).1 ∧ (r i).second=(obs i idx).2 then (1:ℚ) else 0)=_
  simp_rw [localSum,Fintype.prod_sum,Finset.prod_mul_distrib,all];rfl

/-- Physical factorization concerns exact indicators, so this formula also
holds for coincident lines, repeated sites and repeated events. -/
theorem physical_product {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (heavy : ∀i,(r i).d∈dirs (R n)) : recordProb E r =
      ∑u : ∀i,Entry (r i),(∏i,coeff (r i) (u i))*E.prob (totalFirst (patternBlocks r u)) (totalSecond (patternBlocks r u)) := by
  unfold recordProb
  simp_rw [record_atom_expansion E r heavy,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro u _
  unfold HostPopulation.Construction.prob Population.average
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro o _;ring

end
end NoFourCircle.HostFrozenLine
