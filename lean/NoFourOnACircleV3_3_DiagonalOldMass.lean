import NoFourOnACircleV3_3_DiagonalLimits

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open Filter Real TwoColourPopulation ThirdLayer.PopulationTransfer FirstSource
open ThirdLayer.HostGenericTransfer RootTestGeometry RootTestVariance JointPattern.Grid
open FirstDirections PaperScale FrozenLine ThirdLayer.SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

/-- Removing a rational error majorant does not change the actual finite mean. -/
theorem rational_error_limit {a b C e : ℝ} (cp : 0<C)
    (h : ∀δ : ℚ,e≤(δ:ℝ)→a-C*(δ:ℝ)≤b) : a-C*e≤b := by
  by_contra fail
  have gap : 0<a-C*e-b:=by linarith only [not_le.mp fail]
  obtain ⟨δ,lo,hi⟩:=exists_rat_btwn (show e<e+(a-C*e-b)/C by linarith only [div_pos gap cp])
  have mul:=(lt_div_iff₀ cp).mp (show (δ:ℝ)-e<(a-C*e-b)/C by linarith only [hi])
  have out:=h δ lo.le
  nlinarith only [mul,out]

def oldSize {c n} (E : Construction c n) : ℚ :=
  E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))
def hostOldSize {c n} (E : HostPopulation.Construction c n (squareHost n)) : ℚ :=
  E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))

theorem old_size_rational {c n} (E : Construction c n) (law : PatternLaw E)
    (rank : 2≤R n) (δ : ℚ) (cap : envelope n E.H 2≤(δ:ℝ)) :
    (n:ℚ)*(E.α+E.β-2*δ)≤oldSize E := by
  let B:=(squarePoints n).toFinset
  let d:=dir (.row)
  have hd : d∈dirs (R n):=dirs_special E.window.positiveR .row
  have each (p : GridPoint) (hp : p∈B) : (E.α+E.β-2*δ)/(n:ℚ)≤E.prob [p] []+E.prob [] [p]:=by
    have mem : p∈line n d p:=by
      apply List.mem_toFinset.mpr;apply List.mem_filter.mpr
      exact ⟨List.mem_toFinset.mp hp,by simp [parallel]⟩
    obtain ⟨a,b,_⟩:=physical_entries E law δ cap rank d p hd
    have f:=a ⟨p,mem⟩; have g:=b ⟨p,mem⟩
    rw [(table_cylinders E d p hd).1] at f
    rw [(table_cylinders E d p hd).2.1] at g
    obtain ⟨f',_⟩:=abs_le.mp f
    obtain ⟨g',_⟩:=abs_le.mp g
    change -(δ/n)≤E.prob [p] []-E.α/n at f'
    change -(δ/n)≤E.prob [] [p]-E.β/n at g'
    rw [sub_div,add_div,mul_div_assoc];linarith
  have old:=Finset.sum_le_sum each
  have size : B.card=n*n:=by
    change ((gridRowsFrom n 0 n).toFinset).card=_
    rw [List.toFinset_card_of_nodup (gridRows_nodup n 0 n),length_gridRowsFrom]
  have hn : (0:ℚ)<n:=by exact_mod_cast E.positive
  rw [Finset.sum_const,←ThirdLayer.SquareReference.old_size_identity E,nsmul_eq_mul,size,Nat.cast_mul] at old
  have val : (n:ℚ)*n*((E.α+E.β-2*δ)/n)=(n:ℚ)*(E.α+E.β-2*δ):=by field_simp
  simpa only [val] using old

theorem old_size_real {c n} (E : Construction c n) (law : PatternLaw E)
    (rank : 2≤R n) :
    (n:ℝ)*((E.α:ℝ)+(E.β:ℝ)-2*envelope n E.H 2)≤(oldSize E:ℝ) := by
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have out:=rational_error_limit (a:=(n:ℝ)*((E.α:ℝ)+(E.β:ℝ)))
    (b:=(oldSize E:ℝ)) (C:=2*n) (e:=envelope n E.H 2) (by positivity)
    (fun δ cap=>by
      have h:=old_size_rational E law rank δ cap
      have real : (n:ℝ)*((E.α:ℝ)+(E.β:ℝ)-2*(δ:ℝ))≤(oldSize E:ℝ):=by exact_mod_cast h
      nlinarith only [real])
  nlinarith only [out]

theorem host_old_size_real {c n} (E : HostPopulation.Construction c n (squareHost n))
    (law : HostPopulation.PatternLaw E) (rank : 2≤R n) :
    (n:ℝ)*((E.α:ℝ)+(E.β:ℝ)-2*envelope n E.H 2)≤(hostOldSize E:ℝ) := by
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have out:=rational_error_limit (a:=(n:ℝ)*((E.α:ℝ)+(E.β:ℝ)))
    (b:=(hostOldSize E:ℝ)) (C:=2*n) (e:=envelope n E.H 2) (by positivity)
    (fun δ cap=>by
      have h:=HostTransfer.old_size_bound E law (fun _ hp=>List.mem_toFinset.mp hp) rank δ cap
      have card : (squareHost n).card=n*n:=by
        change ((gridRowsFrom n 0 n).toFinset).card=_
        rw [List.toFinset_card_of_nodup (gridRows_nodup n 0 n),length_gridRowsFrom]
      rw [card,Nat.cast_mul] at h
      have cancel : (n:ℚ)*n*(E.α+E.β-2*δ)/n=(n:ℚ)*(E.α+E.β-2*δ):=by
        have nq : (n:ℚ)≠0:=by exact_mod_cast (show 0<n from E.positive).ne'
        field_simp
      rw [cancel] at h
      have real : (n:ℝ)*((E.α:ℝ)+(E.β:ℝ)-2*(δ:ℝ))≤(hostOldSize E:ℝ):=by exact_mod_cast h
      nlinarith only [real])
  nlinarith only [out]


def oldLoss (n : ℕ) : ℝ := 28*(n:ℝ)^(-(1/100000):ℝ)+2*universalError n
def labelLoss (n : ℕ) : ℝ := universalError n+2*oldLoss n

theorem old_loss_tends : Tendsto oldLoss atTop (nhds 0) := by
  have p : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1/100000):ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100000)).comp tendsto_natCast_atTop_atTop
  simpa only [oldLoss,mul_zero,add_zero] using (p.const_mul 28).add (universal_error_tends.const_mul 2)
theorem label_loss_tends : Tendsto labelLoss atTop (nhds 0) := by
  simpa only [labelLoss,mul_zero,add_zero] using universal_error_tends.add (old_loss_tends.const_mul 2)

theorem eventual_envelope {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀h : ℝ,2≤h→h≤H n→envelope n h 2≤universalError n := by
  filter_upwards [eventual_geometry allowed] with n geo
  intro h hh wide
  have out:=error_majorant geo.1 (H n) h 1 1 hh wide geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 (by norm_num only [mul_one,sub_self,mul_zero]; positivity)
  have a : 0≤h/(n:ℝ):=div_nonneg (by linarith only [hh]) (Nat.cast_nonneg n)
  have b : 0≤1/(3*(n:ℝ)^2):=by positivity
  norm_num only [mul_one,sub_self,mul_zero,add_zero] at out
  linarith only [out,a,b]

theorem square_old_size_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : Construction c n),PatternLaw E→NearUnit E→(E.H:ℝ)≤H n→
      (2-oldLoss n)*(n:ℝ)≤(oldSize E:ℝ) := by
  filter_upwards [eventual_geometry allowed,eventual_envelope allowed] with n geo env
  intro c E law near wide
  have e:=env E.H (by exact_mod_cast E.width.le) wide
  have old:=old_size_real E law geo.2.1
  have coef : 2-oldLoss n≤(E.α:ℝ)+(E.β:ℝ)-2*envelope n E.H 2:=by
    unfold oldLoss
    linarith only [near.1.1,near.2.1,e]
  exact (mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg n)).trans (by simpa only [mul_comm] using old)

theorem host_old_size_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : HostPopulation.Construction c n (squareHost n)),
      HostPopulation.PatternLaw E→HostThird.NearUnit E→(E.H:ℝ)≤H n→
      (2-oldLoss n)*(n:ℝ)≤(hostOldSize E:ℝ) := by
  filter_upwards [eventual_geometry allowed,eventual_envelope allowed] with n geo env
  intro c E law near wide
  have e:=env E.H (by exact_mod_cast E.width.le) wide
  have old:=host_old_size_real E law geo.2.1
  have coef : 2-oldLoss n≤(E.α:ℝ)+(E.β:ℝ)-2*envelope n E.H 2:=by
    unfold oldLoss
    linarith only [near.1.1,near.2.1,e]
  exact (mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg n)).trans (by simpa only [mul_comm] using old)


theorem square_chord_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : Construction c n),PatternLaw E→NearUnit E→(E.H:ℝ)≤H n→
      (expectedOld E:ℝ)≤(2/3+universalError n)*(n:ℝ) := by
  filter_upwards [eventual_geometry allowed] with n geo
  intro c E law near wide
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) E.α E.β (by positivity) geo.2.2.2.2.2 near.1 near.2
  have bound:=(expected_old_bound E law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)).trans
    (error_majorant geo.1 (H n) E.H E.α E.β (by exact_mod_cast E.width.le)
      wide geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2)
  have hi:=(abs_le.mp bound).2
  exact (div_le_iff₀ (by exact_mod_cast (show 0<n from E.positive) : (0:ℝ)<n)).mp (by linarith only [hi])

theorem host_chord_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : HostPopulation.Construction c n (squareHost n)),
      HostPopulation.PatternLaw E→HostThird.NearUnit E→(E.H:ℝ)≤H n→
      (hostExpectedOld E:ℝ)≤(2/3+universalError n)*(n:ℝ) := by
  filter_upwards [eventual_geometry allowed] with n geo
  intro c E law near wide
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) E.α E.β (by positivity) geo.2.2.2.2.2 near.1 near.2
  have bound:=(host_expected_old_bound E law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)).trans
    (error_majorant geo.1 (H n) E.H E.α E.β (by exact_mod_cast E.width.le)
      wide geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2)
  have hi:=(abs_le.mp bound).2
  exact (div_le_iff₀ (by exact_mod_cast (show 0<n from E.positive) : (0:ℝ)<n)).mp (by linarith only [hi])

end
end NoFourCircle.DiagonalOverview
