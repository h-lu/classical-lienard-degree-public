module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily

@[expose] public section

/-! Two monomials with coefficients vanishing at independent powers of a
single parameter. The constant specialization is the original polynomial. -/
noncomputable section
namespace SparseLienard
open Polynomial

def twoPowerFamily (E : ℝ[X]) (a b : ℝ) (k l m n : ℕ) : ℝ[X][X] :=
  E.map C+C (C a*X^k)*X^m+C (C b*X^l)*X^n

theorem specialize_twoPowerFamily (E : ℝ[X]) (a b : ℝ) (k l m n : ℕ) (u : ℝ) :
    specialize (twoPowerFamily E a b k l m n) u=E+C (a*u^k)*X^m+C (b*u^l)*X^n := by
  simp only [twoPowerFamily,specialize_add,specialize_mul,specialize_constant]
  simp [specialize,coe_evalRingHom]

theorem twoPowerFamily_zero (E : ℝ[X]) (a b : ℝ) {k l : ℕ} (hk : k≠0) (hl : l≠0) (m n : ℕ) :
    specialize (twoPowerFamily E a b k l m n) 0=E := by simp [specialize_twoPowerFamily,zero_pow hk,zero_pow hl]

end SparseLienard
