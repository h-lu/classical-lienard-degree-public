module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingDescentAction

public section

/-! A first variation from a fixed axis endpoint to a moving regular
level. The first-order perturbation of the launch level is retained. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem regular_rising_variation {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A → ℝ[X]} (smooth : SmoothPoly J) {E g : ℝ[X]}
    (slope : ∀ x, E.derivative.eval x=x*g.eval x) {l : Filter ι} {v : ι → A} {w : A}
    (vl : Tendsto v l (𝓝 w)) {t z : ι → ℝ} {a b : ℝ} (tl : Tendsto t l (𝓝 0)) (tn : ∀ᶠ i in l, t i≠0)
    (zl : Tendsto z l (𝓝 a)) (regular : E.derivative.eval a≠0)
    (jet : ∀ x, (J w).derivative.eval x=x*(J w).derivative.divX.eval x) (axis : g.eval 0=0)
    (level : Tendsto (fun i => ((E+C (t i)*J (v i)).eval (z i)-E.eval a)/t i) l (𝓝 b)) :
    Tendsto (fun i => (slopeIntegral (E+C (t i)*J (v i)).derivative.divX (E+C (t i)*J (v i)).derivative.divX
      0 (z i)-slopeIntegral g g 0 a)/t i) l (𝓝 (radialVariation g (J w) a+g.eval a*b)) := by
  let k := fun i => (J i).derivative.divX
  have gs : E.derivative.divX=g := by
    have fact : E.derivative=X*g := by apply Polynomial.funext; intro x; simpa using slope x
    rw [fact]; ext n; simp [coeff_divX]
  have jz := smooth.eval.continuous.continuousAt.tendsto.comp (vl.prodMk_nhds zl)
  let correction := fun i => ((E+C (t i)*J (v i)).eval (z i)-E.eval a)/t i-(J (v i)).eval (z i)
  have corrected : Tendsto correction l (𝓝 (b-(J w).eval a)) := level.sub jz
  have motion := moving_level_observable (E.hasDerivAt a) (slopeIntegral_hasDerivAt g a) regular zl corrected tn (by
    filter_upwards [tn] with i nz
    simp only [correction,eval_add,eval_C_mul]
    field_simp; ring)
  have dn : a*g.eval a≠0 := (slope a) ▸ regular
  have simplify : a*g.eval a*g.eval a*(b-(J w).eval a)/E.derivative.eval a=g.eval a*(b-(J w).eval a) := by
    rw [slope]; field_simp [left_ne_zero_of_mul dn,right_ne_zero_of_mul dn]
  rw [simplify] at motion
  have cross := (SmoothPoly.fixed g).slopeIntegral_limit smooth.derivPoly.divXPoly vl (tendsto_const_nhds (x := 0)) zl
  have quad := smooth.derivPoly.divXPoly.slopeIntegral_limit smooth.derivPoly.divXPoly vl (tendsto_const_nhds (x := 0)) zl
  have sum := (motion.add (cross.const_mul 2)).add (tl.mul quad)
  have val := slopeIntegral_variation (g := g) jet 0 a
  simp only [radialVariation,intervalIntegral.integral_same] at val
  change 2*slopeIntegral g (k w) 0 a=radialVariation g (J w) a-0+g.eval a*(J w).eval a-g.eval 0*(J w).eval 0 at val
  rw [axis,zero_mul,sub_zero,sub_zero] at val
  convert sum.congr' _ using 2
  · dsimp only [k] at val
    linarith only [val]
  · filter_upwards [tn] with i nz
    simp only [derivative_add,derivative_C_mul,divX_add,divX_C_mul,gs,slopeIntegral_expand]
    field_simp
    ring

end SparseLienard
