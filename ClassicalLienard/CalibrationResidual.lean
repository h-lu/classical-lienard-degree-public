module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapEnergyCompare
public import ClassicalLienard.SelectedLevels
public import ClassicalLienard.ReferenceMatch

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential chart radialChart levelLaunch
set_option maxHeartbeats 800000

def levelGap (P : ℝ[X]) (m j : ℕ) (b R H σ l r : ℝ) (w : ℝ×ℝ) (h : ℝ) :=
  referenceHeight P m j b R H σ w-levelLaunch P m j b σ R l r w h

theorem strength_small {m : ℕ} (gm : 1 < m) :
    Tendsto (fun R : ℝ => (R/R^m)^2) atTop (𝓝 0) := by
  have speed : Tendsto (fun R : ℝ => 1/R^(m-1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  apply (show Tendsto (fun R : ℝ => (1/R^(m-1))^2) atTop (𝓝 0) by simpa using speed.pow 2).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  rw [show R^m=R^(m-1)*R by rw [← pow_succ]; congr 1; omega]; field_simp

/-- The second residual is evaluated at the genuine two incoming
calibration ordinates Δ and 0, independently of the first residual. -/
theorem calibration_residual {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (jp : 1<j) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (M Δ : ℝ) {H u : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    (up : 1<u) (target : crest m P.leadingCoeff u=0) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let gap := fun σ => levelGap P m j (P.coeff j) R H σ D.left D.right w
      0<gap 1 Δ ∧ 0<gap (-1) 0 ∧
      |(-((R/R^m)^2)/(2/R^(m-j)))*Real.log (gap 1 Δ/gap (-1) 0)-jetVariation P m j u w|<η := by
  let b := P.coeff j
  let err := fun R : ℝ => |Δ|/R^j
  have flat : Tendsto err atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [cap_log_difference degree gm jm jp even jo cp nz high zero focus M hp D up target flat ep,
    chart_marks degree (by omega) jm even zero focus b M |Δ| hp D,
    chart_descends degree (by omega) jm even cp b M 1 (.inl rfl) D,
    chart_descends degree (by omega) jm even cp b M (-1) (.inr rfl) D,
    (strength_small (m:=m) (by omega)).eventually_le_const D.gap_pos,eventually_gt_atTop (0:ℝ)] with R compare shoots plus minus small rp
  intro w hw gap
  obtain ⟨x,hx,S,hS,loS,hiS,gapS⟩ := shoots w hw 1 (.inl rfl) Δ le_rfl
  obtain ⟨y,hy,T,hT,loT,hiT,gapT⟩ := shoots w hw (-1) (.inr rfl) 0 (by simp)
  have hR := pow_pos rp m
  have sc : 0<2/R^(m-j) := div_pos (by norm_num) (pow_pos rp _)
  have uS := S.upperAtLevel_eq (by norm_num) (plus w hw) hx hS
  have uT := T.upperAtLevel_eq (by norm_num) (minus w hw) hy hT
  have a : gap 1 Δ=S.reference-S.upper := by
    dsimp only [gap,levelGap]; rw [levelLaunch,uS]; exact congrArg (fun t => t-S.upper) S.reference_eq.symm
  have c : gap (-1) 0=T.reference-T.upper := by
    dsimp only [gap,levelGap]; rw [levelLaunch,uT]; exact congrArg (fun t => t-T.upper) T.reference_eq.symm
  rw [a,c]
  refine ⟨sub_pos.mpr S.upper_lt,sub_pos.mpr T.upper_lt,?_⟩
  have bound : |(Δ/R^m)/(2/R^(m-j))|≤err R := by
    have de : R^m=R^j*R^(m-j) := by rw [← pow_add]; congr 1; omega
    have eq : (Δ/R^m)/(2/R^(m-j))=(Δ/R^j)/2 := by rw [de]; field_simp
    rw [eq,abs_div,abs_div,abs_of_pos (pow_pos rp j),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact half_le_self (div_nonneg (abs_nonneg Δ) (pow_pos rp j).le)
  have inc : Ioo D.left D.right⊆Icc D.left D.cut := (Ioo_subset_Icc_self).trans (Icc_subset_Icc_right (D.separated.trans D.finite).le)
  exact compare w hw x (inc hx) y (inc hy) S T (by simpa only [hS,sub_zero] using bound)
    (by rw [hT,zero_div,sub_zero,zero_div,abs_zero]; exact div_nonneg (abs_nonneg _) (pow_pos rp _).le)
    loS.le hiS loT.le hiT (small.trans gapS.le) (small.trans gapT.le)

end ClassicalLienard.Cap

