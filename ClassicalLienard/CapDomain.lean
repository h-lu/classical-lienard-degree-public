module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MatchedControls

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit levelLaunch chart

/-- The entire positive strip up to the side's true exterior reference
returns. A short shot below the physical interior wall starts the strip. -/
theorem full_reference_strip {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let W := exterior P m j P.leadingCoeff b R w.1 w.2
      let ref := R^m*referenceHeight P m j b R H σ w
      Nonempty (HalfFlight (field W 1) σ ref (-(R^m*H))) ∧
      ∀ h∈Ioc 0 ref, ∃ v, Nonempty (HalfFlight (field W 1) σ h v) := by
  let E := crest m P.leadingCoeff
  have peak := (crest_geometry (m:=m) (by omega) cp).2.2.1
  have pos : 0<E 1 := by rw [show E 1=_ from peak]; positivity
  let tol := min (E 1) (-H-E D.cut)
  have tp : 0<tol := lt_min pos (sub_pos.mpr D.barrier)
  filter_upwards [selected_physical_mark degree gm jm even cp zero focus b M 0 σ side hp D,
    chart_uniform degree jm even b M D.cut tp,eventually_gt_atTop (0:ℝ)] with R marks near rp w hw
  intro W ref
  obtain ⟨_,_,S,_,_,refS⟩ := marks w hw 0 (by simp)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have p := pow_pos rp m
  have dc := D.beyond.trans ((D.interval.trans D.separated).trans D.finite)
  have cc := zero_lt_one.trans dc
  let F := chart P m j b R⁻¹ w
  have lower := (abs_lt.mp (near w hw σ side 1 ⟨zero_le_one,dc.le⟩)).1
  have low : 0<F.eval (σ*1) := by linarith only [lower,(min_le_left (E 1) (-H-E D.cut) : tol≤E 1)]
  have higher := (abs_lt.mp (near w hw σ side D.cut (right_mem_Icc.mpr cc.le))).2
  have outer : F.eval (σ*D.cut)< -H := by linarith only [higher,(min_le_right (E 1) (-H-E D.cut) : tol≤ -H-E D.cut)]
  have scale (x : ℝ) : W.eval (σ*(R*x))=R^m*F.eval (σ*x) := by rw [mul_left_comm σ R x,← chart_scale degree jm rp]
  have stop : W.eval (σ*(R*D.cut))< -(R^m*H) := by rw [scale,← mul_neg]; exact mul_lt_mul_of_pos_left outer p
  have inner : 0<W.eval (σ*R) := by simpa only [mul_one] using (mul_pos p low).trans_eq (scale 1).symm
  have wz : W.eval 0=0 := by simpa only [W,exterior_zero] using zero
  have wf : |W.derivative.eval 0|<2*Real.sqrt 1 := by
    simpa [W,← coeff_zero_eq_eval_zero,coeff_derivative,exterior] using focus
  have endLeg : Nonempty (HalfFlight (field W 1) σ ref (-(R^m*H))) := by
    change S.reference=ref at refS; rw [← refS]; exact ⟨S.refFlight⟩
  refine ⟨endLeg,?_⟩
  intro h hh
  let k := min h (W.eval (σ*R)/2)
  have kp : 0<k := lt_min hh.1 (half_pos inner)
  have kr : k<W.eval (σ*R) := (min_le_right ..).trans_lt (half_lt_self inner)
  obtain ⟨v,⟨A⟩⟩ := halfFlight_of_focus_barrier wz wf zero_lt_one unit kp rp kr
  exact return_strip wz wf zero_lt_one unit (mul_pos rp cc) stop A endLeg.some
    ((min_le_left ..).trans hh.2) h ⟨min_le_left ..,hh.2⟩

/-- Every selected bounded entrance escapes the compact core on the
original upper section, uniformly over all controls in the box. -/
theorem levelLaunch_escapes {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ y, |y|≤A →
      K<R^m*levelLaunch P m j b σ R D.left D.right w y := by
  let E := crest m P.leadingCoeff
  have peak := (crest_geometry (m:=m) (by omega) cp).2.2.1
  have pos : 0<E 1 := by rw [show E 1=_ from peak]; positivity
  let low := E 1/2
  have lp : 0<low := half_pos pos
  have grow := (tendsto_pow_atTop (by omega : m≠0) (α:=ℝ)).atTop_mul_const lp
  filter_upwards [level_selection degree (by omega) jm even cp zero focus b M A σ side hp D,
    chart_uniform degree jm even b M D.cut lp,grow.eventually_gt_atTop K,eventually_gt_atTop (0:ℝ)] with R sel close high rp
  intro w hw y hy
  obtain ⟨x,hx,S,_,up,_,_,_⟩ := (sel.2 w hw).2.2 y hy
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have dc := D.beyond.trans ((D.interval.trans D.separated).trans D.finite)
  have near := (abs_lt.mp (close w hw σ side 1 ⟨zero_le_one,dc.le⟩)).1
  have lower : low≤(chart P m j b R⁻¹ w).eval (σ*1) := by dsimp only [low] at near ⊢; linarith only [near]
  have wall := passed_value_le_upper_hit S.flight (sq_nonneg _) unit zero_lt_one
    ⟨S.time,⟨S.inside.1.le,S.inside.2.le⟩,(D.beyond.trans hx.1).trans_eq S.radial.symm⟩
  exact high.trans_le (mul_le_mul_of_nonneg_left (lower.trans (wall.trans_eq up)) (pow_pos rp m).le)

end ClassicalLienard.Cap

