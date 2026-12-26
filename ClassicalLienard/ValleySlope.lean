module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestClock
public import SparseLienard.MovingDescentAction
public import SparseLienard.CompactUpperGap

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial MeasureTheory SparseLienard
open scoped Topology

/-- Removing the constant term of the derivative leaves a single
explicit correction in the reflected action past its deepest trough. -/
theorem valley_slope_action (q : ℝ[X]) {a r : ℝ} (ap : 0≤a) (ar : a≤r)
    (low : ∀ x∈Icc 0 a, q.eval a≤q.eval x) (rise : MonotoneOn q.eval (Icc a r)) :
    let g := q.derivative.divX
    inwardAction q.eval g r=slopeIntegral g g a r+q.derivative.eval 0*(∫ x in a..r, g.eval x) := by
  intro g
  have min := inwardAction_at_minimum q g ap low
  have gain := inwardAction_rise q g ap ar rise
  rw [min,sub_zero] at gain
  rw [gain,slopeIntegral,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (f:=fun x : ℝ => x*g.eval x*g.eval x) (g:=fun x : ℝ => q.derivative.eval 0*g.eval x)
    (((continuous_id.mul g.continuous).mul g.continuous).intervalIntegrable (μ:=volume) a r)
    ((continuous_const.mul g.continuous).intervalIntegrable (μ:=volume) a r)]
  apply intervalIntegral.integral_congr; intro x _
  have eq := congrArg (eval x) q.derivative.X_mul_divX_add
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at eq
  change (x*g.eval x+q.derivative.eval 0)=q.derivative.eval x at eq
  dsimp only
  rw [← eq,add_mul]

theorem valley_action_error (q : ℝ[X]) {a r C M : ℝ} (ap : 0≤a) (ar : a≤r) (rc : r≤C)
    (low : ∀ x∈Icc 0 a, q.eval a≤q.eval x) (rise : MonotoneOn q.eval (Icc a r))
    (mp : 0≤M) (bound : ∀ x∈Icc 0 C, |q.derivative.divX.eval x|≤M) :
    let g := q.derivative.divX
    |inwardAction q.eval g r-slopeIntegral g g a r|≤ |q.derivative.eval 0| *(C*M) := by
  intro g
  rw [valley_slope_action q ap ar low rise,add_sub_cancel_left,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have f := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=r) (C:=M)
    (f:=g.eval) (fun x hx => by
      rw [uIoc_of_le ar] at hx
      simpa only [Real.norm_eq_abs] using bound x ⟨ap.trans hx.1.le,hx.2.trans rc⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ar)] at f
  exact f.trans (by nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [ap,rc] : r-a≤C) mp])

/-- The squared-slope integral is monotone and Lipschitz in turning
potential on any compact positive descent cut. -/
theorem slope_increment (g : ℝ[X]) {a u v C M : ℝ} (up : 0≤u) (uv : u≤v)
    (vc : v≤C) (mp : 0≤M) (bound : ∀ x∈Icc 0 C, |g.eval x|≤M) :
    0 ≤ slopeIntegral g g a v-slopeIntegral g g a u ∧
    slopeIntegral g g a v-slopeIntegral g g a u≤M^2*(v^2/2-u^2/2) := by
  let f := fun x : ℝ => x*g.eval x*g.eval x
  have fc : Continuous f := (continuous_id.mul g.continuous).mul g.continuous
  have split : slopeIntegral g g a v-slopeIntegral g g a u=∫ x in u..v, f x := by
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (fc.intervalIntegrable a u) (fc.intervalIntegrable u v)
    change (∫ x in a..v, f x)-(∫ x in a..u, f x)=_; linarith only [add]
  rw [split]
  refine ⟨intervalIntegral.integral_nonneg uv (fun x hx => by dsimp only [f]; nlinarith only [mul_nonneg (up.trans hx.1) (sq_nonneg (g.eval x))]),?_⟩
  have cap := intervalIntegral.integral_mono_on (μ:=volume) uv (fc.intervalIntegrable u v)
    ((continuous_const.mul continuous_id).intervalIntegrable u v) (g:=fun x : ℝ => M^2*x)
    (fun x hx => by
      have val := bound x ⟨up.trans hx.1,hx.2.trans vc⟩
      have sq := (sq_le_sq₀ (abs_nonneg (g.eval x)) mp).mpr val
      rw [sq_abs] at sq
      dsimp only [f]; nlinarith only [mul_le_mul_of_nonneg_left sq (up.trans hx.1)])
  apply cap.trans_eq
  rw [intervalIntegral.integral_const_mul,integral_id]; ring

end ClassicalLienard.Cap

