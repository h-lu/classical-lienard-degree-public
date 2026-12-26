module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FocusOrigin

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology

/-- The positive quadratic germ and the two positive tails give a single
quadratic minorant on the entire real axis. -/
theorem quadratic_minorant {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (germ : 0<P.coeff 2) (positive : ∀ x : ℝ, x≠0 → 0<P.eval x)
    (deg : 2≤P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) :
    ∃ c>0, ∀ x : ℝ, c*x^2 ≤ P.eval x := by
  obtain ⟨Q,factor⟩ := (double_zero_iff _).mpr ⟨zero,slope⟩
  have eq (x : ℝ) : P.eval x=x^2*Q.eval x := by simp [factor]
  have gp : 0 < Q.eval 0 := by
    rw [factor,show (2:ℕ) = 0+2 from rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at germ
    exact germ
  have qp (x : ℝ) : 0<Q.eval x := by
    rcases eq_or_ne x 0 with rfl|xn
    · exact gp
    · exact pos_of_mul_pos_right (eq x ▸ positive x xn) (sq_nonneg x)
  obtain ⟨R,r⟩ := even_polynomial_tail (P:=P) rfl even top (.inl rfl)
  obtain ⟨L,l⟩ := even_polynomial_tail (P:=P) rfl even top (.inr rfl)
  let K := max (1:ℝ) (max R L)
  have one : 1≤K := le_max_left _ _
  obtain ⟨v,_,least⟩ := (isCompact_Icc (a := -K) (b := K)).exists_isMinOn (f:=Q.eval)
    (nonempty_Icc.mpr (by linarith)) Q.continuous.continuousOn
  let c := min (P.leadingCoeff/2) (Q.eval v)
  have far {x : ℝ} (large : K≤x) : c*x^2 ≤ (P.leadingCoeff/2)*x^(P.natDegree:ℝ) := by
    rw [Real.rpow_natCast]
    exact mul_le_mul (min_le_left _ _) (pow_le_pow_right₀ (one.trans large) deg) (sq_nonneg x) (half_pos top).le
  refine ⟨c,lt_min (half_pos top) (qp v),?_⟩
  intro x
  by_cases left : x < -K
  · have farLeft : K≤ -x := by linarith
    have h := (far farLeft).trans (l (-x) ((le_max_right R L).trans ((le_max_right 1 _).trans farLeft)))
    simpa using h
  by_cases right : K<x
  · simpa using (far right.le).trans (r x ((le_max_left R L).trans ((le_max_right _ _).trans right.le)))
  · rw [eq]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (least ⟨le_of_not_gt left,le_of_not_gt right⟩)) (sq_nonneg x) |>.trans_eq (mul_comm _ _)

/-- A uniform physical parabola confines every upper-launched arc. The
constants do not depend on the launch, the scale, the parameter or the side. -/
theorem core_parabolic_bound {P : ℝ[X]} {η c : ℝ} (ep : 0<η) (cp : 0<c)
    (floor : ∀ x : ℝ, c*x^2 ≤ P.eval x) :
    ∃ A>0, ∃ B>0, ∀ L>0, ∀ a ∈ Icc (-1:ℝ) 0, ∀ {σ h b : ℝ}, σ*σ=1 →
      ∀ H : HalfFlight (field (quadraticCore P η L a) 1) σ h b,
        ∀ t ∈ Icc 0 H.time, A*(H.path t 0)^2 ≤ H.path t 1+B := by
  let A := c/(2*η)
  have ap : 0<A := div_pos cp (by positivity)
  let D := 1/(4*A)
  have dp : 0<D := by dsimp [D]; positivity
  let B := D+1/(2*A)
  refine ⟨A,ap,B,add_pos dp (by positivity),?_⟩
  intro L lp a rot σ h b unit H
  have minor (x : ℝ) : -(D : ℝ)+A*x^2 ≤ (quadraticCore P η L a).eval x := by
    have low := mul_le_mul_of_nonneg_left (floor (x/L)) (div_pos (sq_pos_of_pos lp) ep).le
    have norm : (L^2/η)*(c*(x/L)^2)=2*A*x^2 := by dsimp [A]; field_simp
    rw [norm] at low
    have amag : |a|≤1 := abs_le.mpr ⟨rot.1,rot.2.trans zero_le_one⟩
    have lin : -|x|≤a*x := by
      have ax : |a*x| ≤ |x| := by simpa [abs_mul] using mul_le_mul_of_nonneg_right amag (abs_nonneg x)
      exact (neg_le_neg ax).trans (neg_abs_le _)
    have sq : 0≤A*x^2-|x|+D := by
      apply nonneg_of_mul_nonneg_left (b:=4*A) _ (by positivity)
      calc 0 ≤ (2*A*|x|-1)^2 := sq_nonneg _
        _ = 4*A^2*|x|^2 - 4*A*|x|+1 := by ring
        _ = (A*x^2-|x|+D)*(4*A) := by rw [sq_abs]; dsimp [D]; field_simp
    rw [core_eval,verticalScale]; linarith
  have bound := H.parabolic_barrier unit ap (m := -D) (by linarith only [H.upper_pos,dp,show 0<1/(2*A) by positivity])
    (fun r _ => by simpa [mul_pow,show σ^2=1 by simpa [pow_two] using unit] using minor (σ*r))
  intro t ht
  have cmp := bound t ht
  rw [mul_pow,show σ^2=1 by simpa [pow_two] using unit,one_mul] at cmp
  dsimp only [B]; linarith

/-- The two endpoint tests suffice for one interior reference. Rotation
also gives uniqueness throughout the full allowed parameter interval. -/
theorem reference_of_face_signs {P : ℝ[X]} (zero : P.eval 0=0) {h : ℝ}
    (flies : ∀ a ∈ Icc (-1:ℝ) 0, Bilateral (tilt P a) h)
    (lo : 0<displacement (tilt P (-1)) h) (hi : displacement (tilt P 0) h<0) :
    ∃! a, a ∈ Ioo (-1:ℝ) 0 ∧ displacement (tilt P a) h=0 := by
  let f := fun a => displacement (tilt P a) h
  have neg (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : deriv f a<0 := tilt_displacement_deriv_neg zero (flies a ha)
  have cont : ContinuousOn f (Icc (-1:ℝ) 0) := fun a ha =>
    (differentiableAt_of_deriv_ne_zero (neg a ha).ne).continuousAt.continuousWithinAt
  have anti : StrictAntiOn f (Icc (-1:ℝ) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont
    intro a ha; rw [interior_Icc] at ha
    exact neg a ⟨ha.1.le,ha.2.le⟩
  obtain ⟨a,ha,hit⟩ := intermediate_value_Icc' (f:=f) (by norm_num : (-1:ℝ)≤0) cont (show (0:ℝ) ∈ Icc (f 0) (f (-1)) from ⟨hi.le,lo.le⟩)
  have inside : a ∈ Ioo (-1:ℝ) 0 := ⟨ha.1.lt_of_ne (by rintro rfl; exact lo.ne hit.symm), ha.2.lt_of_ne (by rintro rfl; exact hi.ne hit)⟩
  exact ⟨a,⟨inside,hit⟩,fun b hb => anti.injOn ⟨hb.1.1.le,hb.1.2.le⟩ ha (hb.2.trans hit.symm)⟩

end ClassicalLienard

