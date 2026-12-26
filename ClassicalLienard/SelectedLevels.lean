module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestReferences
public import ClassicalLienard.AnnularSlope
public import SparseLienard.DescendingHeightPartner

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential chart radialChart upperAtLevel
set_option maxHeartbeats 600000

/-- Normalized upper intercept for a turn at a specified original ordinate. -/
def levelLaunch (P : ℝ[X]) (m j : ℕ) (b σ R l r : ℝ) (w : ℝ×ℝ) (y : ℝ) :=
  upperAtLevel (chart P m j b R⁻¹ w) ((R/R^m)^2) σ l r (y/R^m)

theorem chart_descends {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, DescendsOn (chart P m j b R⁻¹ w) σ D.left D.right := by
  filter_upwards [regular_chart_crest degree two jm even cp b M σ side D] with R regular w hw x hx
  let Q := radialChart P m j b σ R⁻¹ w
  let F := chart P m j b R⁻¹ w
  have radial (t : ℝ) : Q.eval t=F.eval (σ*t) := radialChart_eval ..
  have jet := Q.hasDerivAt x
  rw [funext radial] at jet
  have eq : Q.derivative.eval x=σ*F.derivative.eval (σ*x) := by
    convert! jet.unique ((F.hasDerivAt _).comp x ((hasDerivAt_id x).const_mul σ)) using 1
    simp; ring
  let G := (regular w hw).some
  exact eq ▸ G.descent x ⟨G.before.trans_le hx.1,hx.2.trans (D.separated.trans D.finite).le⟩

private theorem upper_order {F : ℝ[X]} {ε σ h k b c : ℝ} (S : HalfFlight (field F ε) σ h b)
    (T : HalfFlight (field F ε) σ k c) (zero : F.eval 0=0) (ep : 0<ε) (unit : σ*σ=1)
    (order : turnRadius F ε σ h<turnRadius F ε σ k) : h<k := by
  have rp : 0≤turnRadius F ε σ h := Real.sqrt_nonneg _
  have early : turnPotential F ε σ h<turnPotential F ε σ k := by
    linarith only [S.turnRadius_sq ep zero,T.turnRadius_sq ep zero,pow_lt_pow_left₀ order rp (by decide : 2≠0)]
  let φ := fun u => F.eval (σ*potentialRadius u)
  have fc : Continuous φ := F.continuous.comp (continuous_const.mul potentialRadius_continuous)
  have profile (x : ℝ) (xp : 0≤x) : φ (x^2/2)=F.eval (σ*x) := by dsimp only [φ]; rw [potentialRadius_sq_div_two xp]
  obtain ⟨U,_⟩ := T.upper_turn_graph ep unit zero profile
  obtain ⟨V,_⟩ := S.upper_turn_graph ep unit zero profile
  simpa only [U.launch,V.launch] using U.later_above V early fc.continuousOn 0 (left_mem_Icc.mpr V.positive.le)

/-- Continuous, strictly decreasing physical-height selection on a whole
bounded interval. The same selections are continuous in both controls. -/
theorem level_selection {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop,
      let launch := levelLaunch P m j b σ R D.left D.right
      let box := Icc (-M) M ×ˢ Icc (-M) M
      (∀ y, |y|≤A → ContinuousOn (fun w => launch w y) box) ∧
      ∀ w∈box, ContinuousOn (launch w) (Icc (-A) A) ∧ StrictAntiOn (launch w) (Icc (-A) A) ∧
        ∀ y, |y|≤A → ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark (chart P m j b R⁻¹ w) ((R/R^m)^2) σ H z,
          S.flight.path S.time 1=y/R^m ∧ S.upper=launch w y ∧ S.reference=referenceHeight P m j b R H σ w ∧
          D.buffer<turnRadius (chart P m j b R⁻¹ w) ((R/R^m)^2) σ S.reference ∧
          turnRadius (chart P m j b R⁻¹ w) ((R/R^m)^2) σ S.reference≤D.cut := by
  filter_upwards [chart_marks degree two jm even zero focus b M A hp D,
    chart_descends degree two jm even cp b M σ side D,eventually_gt_atTop (0:ℝ)] with R marks desc rp
  intro launch box
  let F := fun w => chart P m j b R⁻¹ w
  let p := R^m
  let ε := (R/p)^2
  have pp := pow_pos rp m
  have ep := sq_pos_of_pos (div_pos rp pp)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have z (w : ℝ×ℝ) := (chart_focus degree jm zero focus rp b w).1
  have sm : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×ℝ => (F z.1).eval z.2) := by
    simp only [F,chart_eval,crest,dilatedRemainder]; fun_prop
  have shot {w : ℝ×ℝ} (hw : w∈box) {y : ℝ} (hy : |y|≤A) :=
    marks w hw σ side y hy
  constructor
  · intro y hy w hw
    obtain ⟨x,hx,S,lev,_⟩ := shot hw hy
    exact upperAtLevel_continuousWithinAt sm z ep unit hw desc S hx lev
  intro w hw
  have points (y : ℝ) (hy : |y|≤A) := shot hw hy
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,S,lev,_⟩ := points y (abs_le.mpr hy)
    exact ((S.upper_continuous_at_height ep unit (z w) (desc w hw) hx lev).comp (f:=fun a : ℝ => a/p)
      (continuousAt_id.div_const p)).continuousWithinAt
  · intro y hy t ht order
    obtain ⟨x,hx,S,hit,_⟩ := points y (abs_le.mpr hy)
    obtain ⟨v,hv,T,lev,_⟩ := points t (abs_le.mpr ht)
    have xy : (F w).eval (σ*x)<(F w).eval (σ*v) := by
      rw [← S.turning,← T.turning,hit,lev]; exact div_lt_div_of_pos_right order pp
    have radii : v<x := by
      by_contra! rev
      exact xy.not_ge ((desc w hw).strictAntiOn.antitoneOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) rev)
    change upperAtLevel _ _ _ _ _ _<upperAtLevel _ _ _ _ _ _
    rw [T.upperAtLevel_eq unit (desc w hw) hv lev,S.upperAtLevel_eq unit (desc w hw) hx hit]
    exact upper_order T.flight S.flight (z w) ep unit (by rwa [T.radius,S.radius])
  · intro y hy
    obtain ⟨x,hx,S,hit,past,stop,_⟩ := points y hy
    exact ⟨x,hx,S,hit,(S.upperAtLevel_eq unit (desc w hw) hx hit).symm,S.reference_eq,past,stop⟩

end ClassicalLienard.Cap

