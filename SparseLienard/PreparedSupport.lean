module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedDepth
public import SparseLienard.PolynomialInsertion

public section

/-! Reflection and exact support for a separated polynomial preparation. -/
noncomputable section
namespace SparseLienard
open Polynomial Finset

theorem eval_neg_of_support_sign {P : ℝ[X]} {s : ℝ}
    (sign : ∀ k ∈ P.support, (-1:ℝ)^k=s) (r : ℝ) : P.eval (-r)=s*P.eval r := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show -r=(-1:ℝ)*r by ring,mul_pow,sign k hk]
  ring

/-- Even and odd polynomial functions have disjoint exact supports. -/
theorem disjoint_support_of_parity {E Q : ℝ[X]} (even : ∀ x, E.eval (-x)=E.eval x)
    (odd : ∀ x, Q.eval (-x)= -Q.eval x) : Disjoint E.support Q.support := by
  have ev : rescaled E (-1) 1=E := Polynomial.funext fun x => by simp [div_neg,even]
  have od : rescaled Q (-1) 1= -Q := Polynomial.funext fun x => by simp [div_neg,odd]
  apply Finset.disjoint_left.mpr
  intro k hk kq
  have a := congrArg (fun P : ℝ[X] => P.coeff k) ev
  have b := congrArg (fun P : ℝ[X] => P.coeff k) od
  simp only [coeff_rescaled,inv_neg,inv_one,one_mul,coeff_neg] at a b
  have one : (-1:ℝ)^k=1 := by
    apply mul_left_cancel₀ (mem_support_iff.mp hk)
    simpa only [mul_one] using a
  rw [one,mul_one] at b
  exact (mem_support_iff.mp kq) (by linarith only [b])

/-- The two dilations preserve all coefficients on their disjoint supports.
The nonzero seed occupies one additional exponent. -/
theorem preparedPolynomial_support {E Q : ℝ[X]} {m : ℕ} {A b lam : ℝ}
    (ap : A≠0) (bp : b≠0) (lp : lam≠0) (apart : Disjoint E.support Q.support)
    (seed : m∉E.support∪Q.support) :
    (preparedPolynomial E Q m A b lam).support=(E.support∪Q.support)∪{m} := by
  let U := rescaled E A (A^(2*m))
  let V := rescaled Q A (b*A^(2*m-1))
  have eu : U.support=E.support := support_rescaled E ap (pow_ne_zero _ ap)
  have qv : V.support=Q.support := support_rescaled Q ap (mul_ne_zero bp (pow_ne_zero _ ap))
  have uv : (U+V).support=E.support∪Q.support := by
    rw [support_add_separated (eu ▸ qv ▸ apart),eu,qv]
  have ss : (C lam*X^m).support={m} := by rw [C_mul_X_pow_eq_monomial,support_monomial _ lp]
  have ds : Disjoint (U+V).support (C lam*X^m).support := by
    rw [uv,ss]; simpa using seed
  change (U+V+C lam*X^m).support=_
  rw [support_add_separated ds,uv,ss]

end SparseLienard
