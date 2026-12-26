module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RegularParameters
public import SparseLienard.PhysicalRotation

public section

/-! Almost every odd rotation coefficient makes all physical matches
simple at once. The domain is the set of bilateral transverse flights. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory Hilbert16Target
open scoped Topology
attribute [local irreducible] field lowerHit

theorem odd_monomial_rotates {m : ℕ} (odd : Odd m) (x : ℝ) (nz : x≠0) : 0<x*(X^m : ℝ[X]).eval x := by
  simp only [eval_pow,eval_X]
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact mul_pos_of_neg_of_neg neg (odd.pow_neg neg)
  · exact mul_pos pos (pow_pos pos _)

/-- The same full-measure parameter set works for every positive launch
with two actual half-flights, regardless of how many zeros coincide at
the original parameter. -/
theorem ae_simple_physical_matches {P Q : ℝ[X]} {ε : ℝ} (ep : 0<ε)
    (pz : P.eval 0=0) (qz : Q.eval 0=0) (rot : ∀ x≠0, 0<x*Q.eval x) :
    ∀ᵐ a : ℝ ∂volume, ∀ h b : ℝ, HalfFlight (field (P+C a*Q) ε) 1 h b →
      HalfFlight (field (P+C a*Q) ε) (-1) h b →
      deriv (lowerHit (field (P+C a*Q) ε) 1) h≠deriv (lowerHit (field (P+C a*Q) ε) (-1)) h := by
  let X := fun p => field (P+C p*Q) ε
  let D := {z : ℝ × ℝ | ∃ u v, Nonempty (HalfFlight (X z.2) 1 z.1 u) ∧ Nonempty (HalfFlight (X z.2) (-1) z.1 v)}
  let f := fun z : ℝ × ℝ => lowerHit (X z.2) 1 z.1-lowerHit (X z.2) (-1) z.1
  have zero (p : ℝ) : (P+C p*Q).eval 0=0 := by simp [pz,qz]
  have slice {h b p σ : ℝ} (side : σ≠0) (H : HalfFlight (X p) σ h b) :
      ContDiffAt ℝ 1 (fun z : ℝ × ℝ => lowerHit (X z.2) σ z.1) (h,p) :=
    (smooth_lowerHit X (affine_field_smooth P Q ε) H side (by simp [X,zero,H.upper_pos.ne'])
      (by simp [X,zero,H.lower_neg.ne])).comp (h,p) (contDiffAt_snd.prodMk contDiffAt_fst)
  have reg : volume {p | ∃ h, (h,p)∈D ∧ f (h,p)=0 ∧ deriv (fun y => f (y,p)) h=0}=0 := by
    apply exceptional_parameters_null
    · intro z dom _
      obtain ⟨_,_,⟨r⟩,⟨l⟩⟩ := dom
      exact (slice one_ne_zero r).sub (slice (neg_ne_zero.mpr one_ne_zero) l)
    · intro z dom _
      obtain ⟨u,v,⟨r⟩,⟨l⟩⟩ := dom
      have right := r.parameter_derivative_sign (zero z.2) ep (by norm_num) rot
      have left := l.parameter_derivative_sign (zero z.2) ep (by norm_num) rot
      have dr := ((slice one_ne_zero r).comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
      have dl := ((slice (neg_ne_zero.mpr one_ne_zero) l).comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
      have eq := (dr.hasDerivAt.sub dl.hasDerivAt).deriv
      change deriv (fun p => f (z.1,p)) z.2=deriv (fun p => lowerHit (X p) 1 z.1) z.2-
        deriv (fun p => lowerHit (X p) (-1) z.1) z.2 at eq
      rw [eq]
      change 0<1*deriv (fun p => lowerHit (X p) 1 z.1) z.2 at right
      change 0< -1*deriv (fun p => lowerHit (X p) (-1) z.1) z.2 at left
      linarith only [right,left]
  apply ae_iff.mpr (measure_mono_null _ reg)
  intro p bad
  push Not at bad
  obtain ⟨h,b,r,l,eq⟩ := bad
  have dr := ((slice one_ne_zero r).comp h (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have dl := ((slice (neg_ne_zero.mpr one_ne_zero) l).comp h (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  refine ⟨h,⟨b,b,⟨r⟩,⟨l⟩⟩,sub_eq_zero.mpr ((lowerHit_eq r).trans (lowerHit_eq l).symm),?_⟩
  change deriv (fun y => lowerHit (X p) 1 y-lowerHit (X p) (-1) y) h=0
  exact (dr.hasDerivAt.sub dl.hasDerivAt).deriv.trans (sub_eq_zero.mpr eq)

end SparseLienard
