module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Field

public section

/-! Divergence of the literal Liénard vector field in the physical coordinates. -/
noncomputable section
namespace SparseLienard
open Polynomial Hilbert16Target

private theorem eval_pderiv_lift (P : ℝ[X]) (z : Plane) :
    MvPolynomial.eval z (MvPolynomial.pderiv 0 (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)))=
      P.derivative.eval (z 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n r =>
    simp [Polynomial.eval₂_monomial,Polynomial.derivative_monomial,MvPolynomial.pderiv_X,mul_assoc]

theorem divergence_field (P : ℝ[X]) (ε : ℝ) (z : Plane) :
    divergence (field P ε) z= -P.derivative.eval (z 0) := by
  simp [divergence,field,Fin.sum_univ_two,MvPolynomial.pderiv_X,eval_pderiv_lift]

end SparseLienard
