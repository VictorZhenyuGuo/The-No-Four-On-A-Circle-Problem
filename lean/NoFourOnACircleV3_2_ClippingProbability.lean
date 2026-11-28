import NoFourOnACircleV3_2_ClippingFamilies

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid OldHistoryClipping SecondMatching RowConditional PaperScale PaperPattern
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem short_join {ρ : Type} [DecidableEq ρ] (I J : List ρ) (nd : I.Nodup) (j : J=[] ∨ ∃x,J=[x]) :
    (joinSupports I J).Nodup ∧ (joinSupports I J).length≤I.length+1 := by
  rcases j with rfl|⟨x,rfl⟩
  · simp [joinSupports,nd]
  · by_cases h : x∈I <;> simp [joinSupports,nd,h,List.nodup_append]
    intro a ha eq;exact h (eq ▸ ha)

private theorem probes_short {n : ℕ} {heavy : List GridPoint} {H : ℚ} (g : Resources n heavy H)
    (t : List GridPoint × GridTest H) (ht : t∈g.probes) : t.1=[] ∨ ∃x,t.1=[x] := by
  cases g with
  | fixed s =>
    obtain rfl : t=([],s):=by simpa [Resources.probes] using ht
    exact Or.inl rfl
  | partners p d hd s =>
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp ht
    exact Or.inr ⟨u,rfl⟩

def clippingCost (n r t j : ℕ) (H ε gap : ℚ) :=
  (3*(inventory r).length*t:ℕ)*(varianceBudget n (dirs r).length (j+1) ε H/gap^2)

theorem actual_clipping_probability {n : ℕ} (w : Window n) (hn : 1≤n) (L : Law) (I : List GridPoint)
    (Q : List (Site n)) (H μ ε σ gap : ℚ) (cut : ℕ) (hp : 2<H) (hm : 0≤μ ∧ μ≤1) (ep : 0≤ε ∧ 2*ε≤1)
    (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1) (gp : 0<gap) (nd : I.Nodup) (size : I.length+11≤cut)
    (ip : 0 < inclusion L I) (support : ∀o∈L.outcomes,gridOK n (dirs (R n)) o=true)
    (src : SourceLaw L (gridOK n (dirs (R n))) μ ε cut)
    (dummy : ∀i : Dir (R n), W H≤(1+σ)*coeff (R n) (slot 1 i)*n)
    (slack : ∀i : Role (R n),centerError (dirs (R n)) H+gap≤σ*(coeff (R n) i*n)) :
    mean (conditionalLaw L I ip) (fun o=>if clippedAt (oldSites n o) H σ Q then 1 else 0) ≤
      clippingCost n (R n) Q.length I.length H ε gap := by
  let ds:=dirs (R n)
  let fs:=groups w.positiveR H hp Q
  let V:=varianceBudget n ds.length (I.length+1) ε H
  have h0 : 0≤H:=by linarith
  have vpos : 0≤V := by
    dsimp only [V,varianceBudget]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg ep.1 (sq_nonneg _)) (Nat.cast_nonneg _))
  have budget (g : Resources n ds H) (t) (ht : t∈g.probes) : t.2.cost n ds (joinSupports I t.1) μ ε ≤ V := by
    apply (t.2.cost_bound n ds _ μ ε hn h0 hm.1 ep nm dirs_nonzero).trans
    have len := (short_join I t.1 nd (probes_short g t ht)).2
    have le : ((joinSupports I t.1).length:ℚ)≤((I.length+1:ℕ):ℚ) := by exact_mod_cast len
    dsimp only [V,varianceBudget]
    gcongr
    exact add_nonneg (mul_nonneg ep.1 (sq_nonneg _)) (Nat.cast_nonneg _)
  have g:=many_resources n ds I fs L cut hn hp hm ep nm dirs_nonzero support src ip
    (fun a _ t ht=>(short_join I t.1 nd (probes_short a t ht)).1)
    (fun a _ t ht=>by have := (short_join I t.1 nd (probes_short a t ht)).2;omega)
    gap V gp vpos (fun a _ t ht=>budget a t ht)
  have cmp:=mean_le (conditionalLaw L I ip) (fun o=>if clippedAt (oldSites n o) H σ Q then (1:ℚ) else 0)
    (fun o=>if fs.any (fun a=>a.trips μ gap o) then 1 else 0) (by
      intro o ho
      have legal:=(as_ok n ds o).mpr (support o (List.mem_filter.mp ho).1)
      have image:=old_sites_image o (fun x hx=>List.mem_toFinset.mp (legal.1 (List.mem_toFinset.mpr hx)))
      by_cases yes : clippedAt (oldSites n o) H σ Q=true
      · have tr:=clipping_covered w hn _ o image legal Q H μ σ gap hp hm.1 nm mh dummy slack yes
        change (if clippedAt (oldSites n o) H σ Q then (1:ℚ) else 0) ≤ (if (groups w.positiveR H hp Q).any _ then 1 else 0)
        rw [if_pos yes,if_pos tr]
      · dsimp only;rw [if_neg yes];split <;> norm_num)
  simpa only [fs,count_groups,clippingCost,V,ds] using cmp.trans g
end
end NoFourCircle.SecondGraph
