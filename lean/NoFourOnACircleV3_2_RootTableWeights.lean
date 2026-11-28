import NoFourOnACircleV3_2_RootTableIntegral
import NoFourOnACircleV3_2_CutoffMoment

/-! # Physical two-root response coefficients on the merged table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def readLine {r n p q U V} (F : @Table r n p q U V) (x : Site) (i : Index r) : LineRecords.Record Site :=
  if h : key x i∈merged p q U V then siteRecord (F ⟨key x i,h⟩) else .empty

def lineResponse {r n p q U V} (m : Model) (F : @Table r n p q U V) (x : Site) (D : List (Index r)) :=
  Nibble.product (D.map (fun i=>m.response (direction r i) x (readLine F x i) false none))

def tableAxes {r n p q U V} (F : @Table r n p q U V) (x : Site) (D : List (Index r)) :=
  D.flatMap (fun i=>axisList x (readLine F x i))

/-- All true special responses and actual queried axes of any chosen
subinventory can be read from the same underlying complete assignment. -/
theorem observed_line_product {c n} (E : Construction c n) (m : Model) (dm : m.dirs=inventory (R n))
    (p q x : Site) (U V : Finset (Index (R n))) (D : List (Index (R n)))
    (inD : ∀i∈D,key x i∈merged p q U V) (j : E.population.Ω) :
    let M:=asExperiment E
    let F:=physicalTable E p q U V j
    eval (M.first j) (M.second j) (lineProduct m (grid n) x (D.map (direction (R n))))=
      lineResponse m F x D *((tableAxes F x D).map (vacancy (heavyB (R n)) (M.first j) (M.second j))).prod := by
  intro M F
  have hist:=physical_history M m dm E.support j
  have ds (d) (hd : d∈D.map (direction (R n))) : d∈m.dirs := by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hd
    rw [dm];exact List.get_mem ..
  have obs (i) (hi : i∈D) : readLine F x i=actualRecord (direction (R n) i) x (M.first j) (M.second j) := by
    rw [readLine,dif_pos (inD i hi)]
    exact observed_table_record E p q x U V i (inD i hi) j
  have coeff : D.map (fun i=>m.response (direction (R n) i) x (readLine F x i) false none)=
      D.map (fun i=>m.response (direction (R n) i) x (actualRecord (direction (R n) i) x (M.first j) (M.second j)) false none) :=
    List.map_congr_left (fun i hi=>by rw [obs i hi])
  have ax : tableAxes F x D=D.flatMap (fun i=>axisList x (actualRecord (direction (R n) i) x (M.first j) (M.second j))) :=
    by
    unfold tableAxes
    simp only [List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left (fun i hi=>by rw [obs i hi]))
  rw [eval_line_product _ _ _ _ _ hist.first hist.second hist.axes _ (fun d hd=>hist.line₁ x d (ds d hd))
    (fun d hd=>hist.line₂ x d (ds d hd)),lineResponse,coeff,ax,heavy_eq m dm]
  simp [List.map_map,List.flatMap_map,Function.comp_def]

theorem deduplicate_axes (heavy : Site→Site→Bool) (S T : List Site) (A B : List Axis) :
    ((A.map (vacancy heavy S T)).prod*(B.map (vacancy heavy S T)).prod)=∏a∈(A++B).toFinset,vacancy heavy S T a := by
  rw [←Finset.prod_map_toList]
  calc _ = ((A++B).map (vacancy heavy S T)).prod := by simp
       _ = _ := by rw [vacancy_product,vacancy_product];simp

/-- Signed coefficients, prescribed partner tags and indicators of root
absence may be included in `factor`. Both complete physical line-response
polynomials and their shared vacancy event occur on the left. -/
theorem dual_line_integral {c n} (E : Construction c n) (m : Model) (dm : m.dirs=inventory (R n))
    (p q : Site) (U V : Finset (Index (R n))) (D J : List (Index (R n)))
    (left : ∀i∈D,key p i∈merged p q U V) (right : ∀i∈J,key q i∈merged p q U V)
    (factor : Table n p q U V→ℚ) :
    let M:=asExperiment E
    let read:=physicalTable E p q U V
    let line (x : Site) (ds : List (Index (R n))) :=lineProduct m (grid n) x (ds.map (direction (R n)))
    let response F:=factor F*lineResponse m F p D*lineResponse m F q J
    let axes F:=(tableAxes F p D++tableAxes F q J).toFinset
    (∑j∈M.atoms,M.law.mass j*factor (read j)*eval (M.first j) (M.second j) (line p D)*eval (M.first j) (M.second j) (line q J))=
      ∑F : Table n p q U V,response F*recordVacancy E (demands n p q U V F) (axes F) := by
  intro M read line response axes
  rw [←table_expectation E p q U V response axes]
  apply Finset.sum_congr rfl
  intro j _
  rw [show eval (M.first j) (M.second j) (line p D)=_ from observed_line_product E m dm p q p U V D left j,
    show eval (M.first j) (M.second j) (line q J)=_ from observed_line_product E m dm p q q U V J right j]
  dsimp only [response,axes,read]
  rw [←deduplicate_axes]
  ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
