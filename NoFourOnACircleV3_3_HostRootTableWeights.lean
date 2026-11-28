import NoFourOnACircleV3_3_HostRootTableIntegral
import NoFourOnACircleV3_3_HostReadLine
import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_2_RootTableWeights
import NoFourOnACircleV3_2_CutoffMoment

/-! # Physical two-root response coefficients on the merged table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

export MergedRootLines (deduplicate_axes)

def lineResponse {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) :=
  Nibble.product (D.map (fun i=>m.response (direction r i) x (readLine F x i) false none))

def tableAxes {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) :=
  D.flatMap (fun i=>axisList x (readLine F x i))

/-- All true special responses and actual queried axes of any chosen
subinventory can be read from the same underlying complete assignment. -/
theorem observed_line_product {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (p q x : Site) (U V : Finset (Index (R n))) (D : List (Index (R n)))
    (inD : ∀i∈D,key x i∈merged p q U V) (j : E.population.Ω) :
    let F:=physicalTable E p q U V j
    eval (HostTransfer.first E j) (HostTransfer.second E j) (lineProduct m (grid n) x (D.map (direction (R n))))=
      lineResponse m F x D *((tableAxes F x D).map (vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j))).prod := by
  intro F
  have hist:=HostTransfer.physical_history E m dm j
  have ds (d) (hd : d∈D.map (direction (R n))) : d∈m.dirs := by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hd
    rw [dm];exact List.get_mem ..
  have obs (i) (hi : i∈D) : readLine F x i=actualRecord (direction (R n) i) x (HostTransfer.first E j) (HostTransfer.second E j) := by
    rw [readLine,dif_pos (inD i hi)]
    exact observed_table_record E p q x U V i (inD i hi) j
  have coeff : D.map (fun i=>m.response (direction (R n) i) x (readLine F x i) false none)=
      D.map (fun i=>m.response (direction (R n) i) x (actualRecord (direction (R n) i) x (HostTransfer.first E j) (HostTransfer.second E j)) false none) :=
    List.map_congr_left (fun i hi=>by rw [obs i hi])
  have ax : tableAxes F x D=D.flatMap (fun i=>axisList x (actualRecord (direction (R n) i) x (HostTransfer.first E j) (HostTransfer.second E j))) :=
    by
    unfold tableAxes
    simp only [List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left (fun i hi=>by rw [obs i hi]))
  rw [eval_line_product _ _ _ _ _ hist.first hist.second hist.axes _ (fun d hd=>hist.line₁ x d (ds d hd))
    (fun d hd=>hist.line₂ x d (ds d hd)),lineResponse,coeff,ax,heavy_eq m dm]
  simp [List.map_map,List.flatMap_map,Function.comp_def]

/-- Signed coefficients, prescribed partner tags and indicators of root
absence may be included in `factor`. Both complete physical line-response
polynomials and their shared vacancy event occur on the left. -/
theorem dual_line_integral {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (p q : Site) (U V : Finset (Index (R n))) (D J : List (Index (R n)))
    (left : ∀i∈D,key p i∈merged p q U V) (right : ∀i∈J,key q i∈merged p q U V)
    (factor : Table n host p q U V→ℚ) :
    let read:=physicalTable E p q U V
    let line (x : Site) (ds : List (Index (R n))) :=lineProduct m (grid n) x (ds.map (direction (R n)))
    let response F:=factor F*lineResponse m F p D*lineResponse m F q J
    let axes F:=(tableAxes F p D++tableAxes F q J).toFinset
    (∑j∈HostTransfer.atoms E,E.population.mass j*factor (read j)*eval (HostTransfer.first E j) (HostTransfer.second E j) (line p D)*eval (HostTransfer.first E j) (HostTransfer.second E j) (line q J))=
      ∑F : Table n host p q U V,response F*recordVacancy E (demands n host p q U V F) (axes F) := by
  intro read line response axes
  rw [←table_expectation E p q U V response axes]
  apply Finset.sum_congr rfl
  intro j _
  rw [show eval (HostTransfer.first E j) (HostTransfer.second E j) (line p D)=_ from observed_line_product E m dm p q p U V D left j,
    show eval (HostTransfer.first E j) (HostTransfer.second E j) (line q J)=_ from observed_line_product E m dm p q q U V J right j]
  dsimp only [response,axes,read]
  rw [←deduplicate_axes]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
