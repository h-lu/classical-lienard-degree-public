module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedCut
public import SparseLienard.DepthConvergence
public import SparseLienard.MovingArc

public section

/-! Uniform exterior data for an arbitrary positive leading term
perturbed by lower-degree polynomials with bounded coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

@[expose] public section
def perturbedPolynomial (E Q R : ℝ[X]) (z : ℝ × ℝ) := E+C z.1*Q+C z.2*R
end

@[simp] theorem perturbedPolynomial_eval (E Q R : ℝ[X]) (z : ℝ × ℝ) (x : ℝ) :
    (perturbedPolynomial E Q R z).eval x=perturbedProfile E Q R z x := by simp [perturbedPolynomial,perturbedProfile]

@[simp] theorem perturbedPolynomial_derivative (E Q R : ℝ[X]) (z : ℝ × ℝ) :
    (perturbedPolynomial E Q R z).derivative=perturbedPolynomial E.derivative Q.derivative R.derivative z := by
  simp [perturbedPolynomial,derivative_add,derivative_mul]

private def polyBound (P : ℝ[X]) (A : ℝ) := ∑ k∈P.support, |P.coeff k| *(1+|A|)^k

private theorem eval_bound (P : ℝ[X]) {A x : ℝ} (hx : |x|≤A) : |P.eval x|≤polyBound P A := by
  unfold polyBound
  rw [eval_eq_sum,Polynomial.sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith [le_abs_self A]) _) (abs_nonneg _)

def familyBound (E Q R : ℝ[X]) (A : ℝ) := polyBound E A+polyBound Q A+polyBound R A

theorem familyBound_nonneg (E Q R : ℝ[X]) (A : ℝ) : 0≤familyBound E Q R A := by
  have pos (P : ℝ[X]) : 0≤polyBound P A := by unfold polyBound; positivity
  exact add_nonneg (add_nonneg (pos E) (pos Q)) (pos R)

theorem perturbedProfile_bound (E Q R : ℝ[X]) {z : ℝ × ℝ} (s : |z.1|≤1) (t : |z.2|≤1)
    {A x : ℝ} (hx : |x|≤A) : |perturbedProfile E Q R z x|≤familyBound E Q R A := by
  have scale {a : ℝ} (ha : |a|≤1) (P : ℝ[X]) : |a*P.eval x|≤polyBound P A := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (eval_bound P hx)
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (eval_bound E hx) (scale s Q))) (scale t R))

theorem perturbed_slope_variation (E Q R : ℝ[X]) {z : ℝ × ℝ} (s : |z.1|≤1) (t : |z.2|≤1) {A : ℝ} (ap : 0≤A) :
    slopeVariation (perturbedPolynomial E Q R z) A≤
      2*familyBound E Q R A+A*familyBound E.derivative Q.derivative R.derivative A := by
  let g := perturbedPolynomial E Q R z
  let D := familyBound E.derivative Q.derivative R.derivative A
  have da : (∫ x in (0:ℝ)..A, |g.derivative.eval x|)≤∫ _ in (0:ℝ)..A, D := by
    apply intervalIntegral.integral_mono_on ap (g.derivative.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    simpa only [g,perturbedPolynomial_derivative,perturbedPolynomial_eval] using
      perturbedProfile_bound E.derivative Q.derivative R.derivative s t (show |x|≤A by simpa only [abs_of_nonneg hx.1] using hx.2)
  have va := perturbedProfile_bound E Q R s t (show |A|≤A by rw [abs_of_nonneg ap])
  have vz := perturbedProfile_bound E Q R s t (show |(0:ℝ)|≤A by simpa)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at da
  unfold slopeVariation; simp only [perturbedPolynomial_eval]
  change (∫ x in (0:ℝ)..A, |(perturbedPolynomial E Q R z).derivative.eval x|)≤A*D at da
  linarith only [da,va,vz]

theorem perturbed_power_tail {E Q R : ℝ[X]} (lp : 0<E.leadingCoeff) (dp : 0<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℝ × ℝ, |z.1|≤1 → |z.2|≤1 →
      E.leadingCoeff/4*x^E.natDegree≤perturbedProfile E Q R z x := by
  let d := E.natDegree
  let c := E.leadingCoeff/4
  have cp : 0<c := div_pos lp (by norm_num)
  have de : E.eraseLead.natDegree<d := by have := E.eraseLead_natDegree_le; dsimp [d]; omega
  filter_upwards [polynomial_remainder_on_tail de cp,polynomial_remainder_on_tail dq cp,
    polynomial_remainder_on_tail dr cp] with x e q r
  intro z s t
  have scale {u v : ℝ} (hu : |u|≤1) (hv : |v|≤c*x^d) : -(c*x^d)≤u*v := by
    have h : |u*v|≤c*x^d := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg v) hu).trans hv
    exact (abs_le.mp h).1
  have lead := congrArg (Polynomial.eval x) E.eraseLead_add_C_mul_X_pow
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at lead
  dsimp only [perturbedProfile]
  have l := (abs_le.mp e).1
  have lq := scale s q
  have lr := scale t r
  dsimp only [d,c] at *
  linarith only [lead,l,lq,lr]

theorem perturbed_rising_tail {E Q R : ℝ[X]} (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree) :
    ∃ K≥(1:ℝ), ∀ x≥K, ∀ z : ℝ × ℝ, |z.1|≤1 → |z.2|≤1 →
      E.leadingCoeff/4*x^(E.natDegree:ℝ)≤perturbedProfile E Q R z x ∧
      E.derivative.leadingCoeff/4*x≤perturbedProfile E.derivative Q.derivative R.derivative z x := by
  have derivDeg := E.natDegree_derivative
  have lower (P : ℝ[X]) (h : P.natDegree<E.natDegree) : P.derivative.natDegree<E.derivative.natDegree := by
    have le := P.natDegree_derivative_le; omega
  have derPos : 0<E.derivative.leadingCoeff := by rw [leadingCoeff_derivative]; exact mul_pos lp (Nat.cast_pos.mpr (by omega))
  have large := perturbed_power_tail lp (by omega : 0<E.natDegree) dq dr
  have rise := perturbed_power_tail derPos (by omega : 0<E.derivative.natDegree) (lower Q dq) (lower R dr)
  obtain ⟨K,good⟩ := ((eventually_ge_atTop (1:ℝ)).and (large.and rise)).exists_forall_of_atTop
  refine ⟨K,(good K le_rfl).1,?_⟩
  intro x hx z s t
  obtain ⟨one,cost,slope⟩ := good x hx
  have power : x≤x^E.derivative.natDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤E.derivative.natDegree by omega)
  exact ⟨by simpa only [Real.rpow_natCast] using cost z s t,
    (mul_le_mul_of_nonneg_left power (div_nonneg derPos.le (by norm_num))).trans (slope z s t)⟩

end SparseLienard
