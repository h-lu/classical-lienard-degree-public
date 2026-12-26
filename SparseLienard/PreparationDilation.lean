module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedValleyTests
public import SparseLienard.CriticalPortrait

@[expose] public section

/-! Positive horizontal and vertical dilations preserve the full
critical portrait and the structural data for balancing a preparation. -/
noncomputable section
namespace SparseLienard
open Polynomial Set Filter

theorem derivative_rescaled_eval (E : ℝ[X]) (A B x : ℝ) :
    (rescaled E A B).derivative.eval x=(B/A)*E.derivative.eval (x/A) := by
  have D := (E.hasDerivAt (x/A)).comp x ((hasDerivAt_id x).div_const A)
  have eq : (rescaled E A B).eval=(fun r : ℝ => B*E.eval (r/A)) := funext (eval_rescaled E A B)
  have d := (rescaled E A B).hasDerivAt x
  rw [eq] at d
  have val := d.unique (D.const_mul B)
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using val

theorem derivative_rescaled (E : ℝ[X]) (A B : ℝ) :
    (rescaled E A B).derivative=rescaled E.derivative A (B/A) := by
  apply Polynomial.funext
  intro x
  rw [derivative_rescaled_eval,eval_rescaled]

def CriticalPortrait.dilate {E : ℝ[X]} {N : ℕ} (O : CriticalPortrait E N) {A B : ℝ} (ap : 0<A) (bp : 0<B) :
    CriticalPortrait (rescaled E A B) N where
  radius i := A*O.radius i
  ordered := fun _ _ ij => mul_lt_mul_of_pos_left (O.ordered ij) ap
  positive i := mul_pos ap (O.positive i)
  critical i := by rw [derivative_rescaled_eval,mul_div_cancel_left₀ _ ap.ne',O.critical,mul_zero]
  simple i := by
    rw [derivative_rescaled,derivative_rescaled_eval,mul_div_cancel_left₀ _ ap.ne']
    exact mul_ne_zero (div_ne_zero (div_ne_zero bp.ne' ap.ne') ap.ne') (O.simple i)
  height_pos i := by simpa only [eval_rescaled,mul_div_cancel_left₀ _ ap.ne'] using mul_pos bp (O.height_pos i)
  terms := by rw [support_rescaled _ ap.ne' bp.ne']; exact O.terms

theorem PreparationProfile.dilate {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    {A B C : ℝ} (ap : 0<A) (bp : 0<B) (cn : C≠0) :
    PreparationProfile (rescaled E A B) (rescaled Q A C) m := by
  refine ⟨P.seed_min,P.seed_odd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [support_rescaled _ ap.ne' bp.ne'] using P.even_low
  · simpa only [support_rescaled _ ap.ne' cn] using P.odd_low
  · rw [coeff_rescaled]; exact mul_pos bp (mul_pos P.coefficient (pow_pos (inv_pos.mpr ap) _))
  · intro x xp; rw [eval_rescaled]; exact mul_pos bp (P.positive _ (div_pos xp ap))
  · simpa only [natDegree_rescaled _ ap.ne' cn,natDegree_rescaled _ ap.ne' bp.ne'] using P.degree
  · rw [leadingCoeff,natDegree_rescaled _ ap.ne' bp.ne',coeff_rescaled]
    exact mul_pos bp (mul_pos P.leading (pow_pos (inv_pos.mpr ap) _))
  · intro x; simp only [eval_rescaled,neg_div,P.even_eval]
  · intro x; simp only [eval_rescaled,neg_div,P.odd_eval,mul_neg]

end SparseLienard
