module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ActionVariation
public import SparseLienard.ValleyAction
public import SparseLienard.PolynomialRateBounds

@[expose] public section

/-! Modulus of the finite lower action in the true turning potential,
and growth on the rising tail. Neither estimate uses a special degree. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology NNReal

def turnInwardAction (q : ℝ → ℝ) (g : ℝ[X]) (u : ℝ) := inwardAction q g (Real.sqrt (2*u))

theorem turnInwardAction_lipschitz {q : ℝ → ℝ} (g : ℝ[X]) {R : ℝ} (rp : 0 ≤ R) (L : ℝ≥0)
    (reg : ContDiff ℝ 1 q) (dq : ∀ x, HasDerivAt q (x*g.eval x) x)
    (bound : ∀ x∈Icc 0 R, |g.eval x| ≤ L) (var : ∀ x∈Icc 0 R, |g.eval 0|+(∫ r in (0:ℝ)..x, |g.derivative.eval r|) ≤ L) :
    LipschitzOnWith (2*L^2) (turnInwardAction q g) (Icc 0 (R^2/2)) := by
  have go {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (vR : v ≤ R^2/2) :
      |turnInwardAction q g v-turnInwardAction q g u| ≤ 2*(L:ℝ)^2*(v-u) := by
    let x := Real.sqrt (2*u)
    let y := Real.sqrt (2*v)
    have x0 : 0≤x := Real.sqrt_nonneg _
    have y0 : 0≤y := Real.sqrt_nonneg _
    have xs : x^2=2*u := Real.sq_sqrt (by positivity)
    have ys : y^2=2*v := Real.sq_sqrt (by linarith)
    have xy : x≤y := Real.sqrt_le_sqrt (by linarith)
    have yR : y≤R := (sq_le_sq₀ y0 rp).mp (by linarith)
    have osc (r : ℝ) (hr : r∈Icc x y) : |q r-q x| ≤ L*(v-u) := by
      apply (profile_potential_bound reg.continuous dq bound x0 hr.1 (hr.2.trans yR)).trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      linarith only [pow_le_pow_left₀ (x0.trans hr.1) hr.2 2,xs,ys]
    exact (inwardAction_turn_shift g reg x0 xy (mul_nonneg L.coe_nonneg (sub_nonneg.mpr uv)) osc
      (bound _ ⟨y0,yR⟩) (var _ ⟨y0,yR⟩)).trans_eq (by ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow]
  rcases le_total u v with uv|vu
  · rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr uv),neg_sub]; exact go hu.1 uv hv.2
  · rw [abs_of_nonneg (sub_nonneg.mpr vu)]; exact go hv.1 vu hu.2

/-- A quantitative lower bound excludes far later turns from the action
minimum. In potential u=r²/2 the lower slope is κ². -/
theorem inwardAction_tail_growth (q g : ℝ[X]) {a b κ : ℝ} (ap : 0<a) (ab : a≤b) (kp : 0≤κ)
    (slope : ∀ x, q.derivative.eval x=x*g.eval x) (rise : ∀ x∈Icc a b, κ*x≤q.derivative.eval x) :
    κ^2*((b^2-a^2)/2) ≤ inwardAction q.eval g b-inwardAction q.eval g a := by
  have mono : MonotoneOn q.eval (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    q.continuous.continuousOn (fun x _ => (q.hasDerivAt x).hasDerivWithinAt)
    (fun x hx => (mul_nonneg kp (ap.le.trans (interior_subset hx).1)).trans (rise x (interior_subset hx)))
  rw [inwardAction_rise q g ap.le ab mono]
  have compare := intervalIntegral.integral_mono_on (μ := volume) ab
    ((continuous_const.mul continuous_id).intervalIntegrable a b)
    ((q.derivative.continuous.mul g.continuous).intervalIntegrable a b)
    (f := fun x => κ^2*x) (g := fun x => q.derivative.eval x*g.eval x) (fun x hx => by
      have xp := ap.trans_le hx.1
      have hi := rise x hx
      rw [slope,mul_comm κ] at hi
      have kg := le_of_mul_le_mul_left hi xp
      rw [slope,show κ^2*x=x*(κ*κ) by ring,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul kg kg kp (kp.trans kg)) xp.le)
  rw [intervalIntegral.integral_const_mul,integral_id] at compare
  linarith only [compare]

end SparseLienard
