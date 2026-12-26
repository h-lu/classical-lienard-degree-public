module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyPrefix

@[expose] public section

/-! The radial action variation on an entire rising arc. All formulas
are for actual integrals of the polynomial profiles. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory Polynomial Filter
open scoped Topology

/-- If `g(r)=E'(r)/r`, this is the first variation `U` at radius `R`. -/
def radialVariation (g Q : ℝ[X]) (R : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..R, (g*Q.derivative-g.derivative*Q).eval x

theorem radialVariation_monomial (a b : ℝ) (e p : ℕ) (he : 0<e) (hp : 0<p) (R : ℝ) :
    radialVariation (C a*X^e) (C b*X^p) R =
      a*b*((p:ℝ)-e)/((p:ℝ)+e)*R^(e+p) := by
  rw [← action_monomial_integral (e := e) (p := p) (by omega)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [derivative_C_mul_X_pow,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  have h₁ : x^e*x^(p-1)=x^(e+p-1) := by rw [← pow_add]; congr 1; omega
  have h₂ : x^(e-1)*x^p=x^(e+p-1) := by rw [← pow_add]; congr 1; omega
  linear_combination a*b*p*h₁-a*b*e*h₂

private theorem integrate_polynomial_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (R : ℝ) :
    (∫ x in (0:ℝ)..R, (∑ i ∈ s, P i).eval x) = ∑ i ∈ s, ∫ x in (0:ℝ)..R, (P i).eval x := by
  simp only [eval_finsetSum]
  exact intervalIntegral.integral_finsetSum (fun i _ => (P i).continuous.intervalIntegrable _ _)

/-- Exact bilinear expansion, including the primitive through zero. -/
theorem radialVariation_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (P : ι → ℝ[X]) (Q : κ → ℝ[X]) (R : ℝ) :
    radialVariation (∑ i ∈ s, P i) (∑ k ∈ t, Q k) R =
      ∑ i ∈ s, ∑ k ∈ t, radialVariation (P i) (Q k) R := by
  let A := fun i k => P i*(Q k).derivative-(P i).derivative*Q k
  have poly : (∑ i ∈ s, P i)*(∑ k ∈ t, Q k).derivative-
      (∑ i ∈ s, P i).derivative*(∑ k ∈ t, Q k) = ∑ i ∈ s, ∑ k ∈ t, A i k := by
    simp only [A,derivative_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_comm
  unfold radialVariation
  rw [poly,integrate_polynomial_sum]
  exact Finset.sum_congr rfl fun i _ => integrate_polynomial_sum t (A i) R

/-- A finite sum of monomials for each of the two profiles produces the
displayed finite sum with the true `(p-e)/(p+e)` factors. -/
theorem radialVariation_sparse {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (e : ι → ℕ) (p : κ → ℕ) (a : ι → ℝ) (b : κ → ℝ)
    (he : ∀ i ∈ s, 0<e i) (hp : ∀ k ∈ t, 0<p k) (R : ℝ) :
    radialVariation (∑ i ∈ s, C (a i)*X^(e i)) (∑ k ∈ t, C (b k)*X^(p k)) R =
      ∑ i ∈ s, ∑ k ∈ t, a i*b k*((p k:ℝ)-e i)/((p k:ℝ)+e i)*R^(e i+p k) := by
  rw [radialVariation_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk =>
    radialVariation_monomial _ _ _ _ (he i hi) (hp k hk) R

end SparseLienard
