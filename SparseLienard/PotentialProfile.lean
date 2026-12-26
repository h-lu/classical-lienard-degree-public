module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Potential

@[expose] public section

/-! A C¹ extension of the radial primitive to the entire potential line.
The half-line u ≥ 0 retains the physical radius r = √(2u). -/

noncomputable section
namespace SparseLienard
open Filter Set Polynomial
open scoped Topology

/-- The extension is linear on negative potentials. The derivative at
the axis follows from X² divisibility without differentiating √u at zero. -/
theorem exists_potential_profile {P : ℝ[X]} (divisible : X^2 ∣ P) (σ : ℝ) :
    ∃ φ g : ℝ → ℝ, Continuous g ∧ (∀ u, HasDerivAt φ (g u) u) ∧
      (∀ r : ℝ, 0 ≤ r → φ (r^2/2) = P.eval (σ*r)) ∧
      ∀ r : ℝ, 0 < r → g (r^2/2) = σ*P.derivative.eval (σ*r)/r := by
  obtain ⟨Q,rfl⟩ := divisible
  let r := fun u : ℝ => Real.sqrt (2*u)
  let a := fun u => 2*σ^2*Q.eval (σ*r u)
  let φ := fun u => u*a u
  let g := fun u => a u+σ^3*r u*Q.derivative.eval (σ*r u)
  have rc : Continuous r := Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
  have ac : Continuous a := continuous_const.mul (Q.continuous.comp (continuous_const.mul rc))
  have gc : Continuous g := ac.add ((continuous_const.mul rc).mul
    (Q.derivative.continuous.comp (continuous_const.mul rc)))
  have at0 : r 0 = 0 := by simp [r]
  have dr (u : ℝ) : HasDerivAt φ (g u) u := by
    rcases lt_trichotomy u 0 with neg|eq|pos
    · have eq : φ =ᶠ[𝓝 u] fun v => v*(2*σ^2*Q.eval 0) := by
        filter_upwards [Iio_mem_nhds neg] with v hv
        change v < 0 at hv
        have rv : r v = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
        simp [φ,a,rv]
      have ru : r u = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      apply HasDerivAt.congr_of_eventuallyEq _ eq
      simpa [g,a,ru] using (hasDerivAt_id u).mul_const (2*σ^2*Q.eval 0)
    · subst u
      rw [hasDerivAt_iff_tendsto_slope]
      have same : slope φ 0 =ᶠ[𝓝[≠] (0:ℝ)] a := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        change x ≠ 0 at hx
        simp [slope_def_field,φ,hx]
      simpa [g,at0] using ac.continuousAt.continuousWithinAt.tendsto.congr' same.symm
    · have ru : 0 < r u := Real.sqrt_pos.mpr (by positivity)
      have rs : (r u)^2 = 2*u := Real.sq_sqrt (by positivity)
      have rd : HasDerivAt r (1/r u) u := by
        convert! ((hasDerivAt_id u).const_mul 2).sqrt (by change 2*u ≠ 0; positivity) using 1
        simp [r]; ring
      have raw := (hasDerivAt_id u).mul (((Q.hasDerivAt (σ*r u)).comp u
        (rd.const_mul σ)).const_mul (2*σ^2))
      convert! raw using 1
      dsimp [g,a]; field_simp
      linear_combination (norm := ring) σ^3*Q.derivative.eval (σ*r u)*rs
  have recover (x : ℝ) (hx : 0 ≤ x) : r (x^2/2) = x := by
    rw [show r (x^2/2) = Real.sqrt (x^2) by dsimp [r]; ring_nf,Real.sqrt_sq hx]
  refine ⟨φ,g,gc,dr,?_,?_⟩
  · intro x hx
    simp [φ,a,recover x hx]
    ring
  · intro x hx
    dsimp only [g,a]
    rw [recover x hx.le]
    simp only [derivative_mul,derivative_pow,derivative_X,eval_add,eval_mul,eval_pow,eval_X,
      eval_C,mul_one]
    field_simp
    ring

/-- Continuous divided difference of a C¹ function, also on the diagonal. -/
def meanDerivative (g : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ t in (0:ℝ)..1, g (y+(x-y)*t)

theorem continuous_meanDerivative {g : ℝ → ℝ} (gc : Continuous g) :
    Continuous (fun z : ℝ × ℝ => meanDerivative g z.1 z.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact gc.comp (continuous_fst.snd.add ((continuous_fst.fst.sub continuous_fst.snd).mul continuous_snd))

theorem meanDerivative_mul_sub {φ g : ℝ → ℝ} (gc : Continuous g)
    (dg : ∀ u, HasDerivAt φ (g u) u) (x y : ℝ) :
    meanDerivative g x y*(x-y) = φ x-φ y := by
  let l := fun t : ℝ => y+(x-y)*t
  have lc : Continuous l := continuous_const.add (continuous_const.mul continuous_id)
  have h (t : ℝ) : HasDerivAt (fun v => φ (l v)) (g (l t)*(x-y)) t := by
    simpa [l,Function.comp_def] using (dg _).comp t (((hasDerivAt_id t).const_mul (x-y)).const_add y)
  have val := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t)
    (((gc.comp lc).mul continuous_const).intervalIntegrable _ _)
  simpa [l,meanDerivative,intervalIntegral.integral_mul_const] using val

end SparseLienard
