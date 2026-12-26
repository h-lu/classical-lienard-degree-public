module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily
public import SparseLienard.PreparedDepth

@[expose] public section

/-! In physical coordinates the preparation is a polynomial in the inverse
scale whenever every supported exponent is at least the reference degree.
Specializing at zero selects exactly the lowest surviving power. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter
open scoped Topology

def preparationFamily (P : ℝ[X]) (d : ℕ) : ℝ[X][X] :=
  ∑ i ∈ P.support, C (C (P.coeff i)*X^(i-d))*X^i

theorem preparationFamily_eval (P : ℝ[X]) (d : ℕ) (u x : ℝ) :
    (specialize (preparationFamily P d) u).eval x=∑ i∈P.support, P.coeff i*u^(i-d)*x^i := by
  simp only [preparationFamily,specialize,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_pow,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,coe_evalRingHom]

theorem preparationFamily_zero {P : ℝ[X]} {d : ℕ} (support : ∀ i∈P.support, d ≤ i) :
    specialize (preparationFamily P d) 0=C (P.coeff d)*X^d := by
  apply Polynomial.funext
  intro x
  rw [preparationFamily_eval,Finset.sum_eq_single d]
  · simp
  · intro i hi ne
    simp [zero_pow (show i-d≠0 by have := support i hi; omega)]
  · intro absent
    simp [Polynomial.notMem_support_iff.mp absent]

theorem preparationFamily_at {P : ℝ[X]} {d : ℕ} (support : ∀ i∈P.support, d ≤ i) {S : ℝ} (sp : 0<S) :
    specialize (preparationFamily P d) S⁻¹=rescaled P S (S^d) := by
  apply Polynomial.funext
  intro x
  rw [preparationFamily_eval,eval_rescaled,eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have split : S^i=S^(i-d)*S^d := by rw [← pow_add,Nat.sub_add_cancel (support i hi)]
  rw [inv_pow,div_pow,split]
  field_simp

def preparedFieldFamily (E Q : ℝ[X]) (m : ℕ) (b : ℝ) : ℝ[X][X] :=
  preparationFamily E (2*m)+(C b : ℝ[X]).map C*preparationFamily Q (2*m-1)

theorem preparedFieldFamily_at {E Q : ℝ[X]} {m : ℕ} (el : ∀ i∈E.support, 2*m ≤ i)
    (ql : ∀ i∈Q.support, 2*m-1 ≤ i) {S : ℝ} (sp : 0<S) (b lam : ℝ) :
    specialize (preparedFieldFamily E Q m b) S⁻¹+C lam*X^m=preparedPolynomial E Q m S b lam := by
  simp only [preparedFieldFamily,specialize_add,specialize_mul,specialize_constant,preparationFamily_at el sp,
    preparationFamily_at ql sp,preparedPolynomial,rescaled,map_mul,mul_assoc]

theorem preparedFieldFamily_zero {E Q : ℝ[X]} {m : ℕ} (el : ∀ i∈E.support, 2*m ≤ i)
    (ql : ∀ i∈Q.support, 2*m-1 ≤ i) (b : ℝ) :
    specialize (preparedFieldFamily E Q m b) 0=C (E.coeff (2*m))*X^(2*m)+C (b*Q.coeff (2*m-1))*X^(2*m-1) := by
  simp only [preparedFieldFamily,specialize_add,specialize_mul,specialize_constant,preparationFamily_zero el,
    preparationFamily_zero ql,map_mul,mul_assoc]

/-- A nonzero diagonal dilation preserves the highest exponent. -/
theorem natDegree_rescaled (P : ℝ[X]) {A B : ℝ} (a : A≠0) (b : B≠0) :
    (rescaled P A B).natDegree=P.natDegree := by
  simp [rescaled,natDegree_comp,natDegree_C_mul b,natDegree_C_mul (inv_ne_zero a)]

/-- Removing the leading term preserves every lower-axis vanishing order. -/
theorem eraseLead_preserves_zero_order {P : ℝ[X]} {k : ℕ} (zero : X^k∣P) : X^k∣P.eraseLead := by
  apply X_pow_dvd_iff.mpr
  intro i small
  simp [eraseLead_coeff,(X_pow_dvd_iff.mp zero) i small]

end SparseLienard
