module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalParameterFlow
public import SparseLienard.TurnResponse

public section

/-! Strict physical coefficient derivative of the ordinary lower hit.
The determinant of the velocity and parameter response satisfies an
inhomogeneous scalar equation on the actual first flight. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 550000

theorem negative_linear_forcing {a d : ℝ → ℝ} {T : ℝ} (tp : 0<T)
    (ac : ContinuousOn a (Icc 0 T)) (dc : ContinuousOn d (Icc 0 T)) (zero : d 0=0)
    (forced : ∀ t∈Ioo 0 T, ∃ q<0, HasDerivAt d (a t*d t+q) t) : d T<0 := by
  let clip := fun t => max 0 (min T t)
  have cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have mem (t : ℝ) : clip t∈Icc 0 T := ⟨le_max_left _ _,max_le tp.le (min_le_left _ _)⟩
  have fixed t (ht : t∈Icc 0 T) : clip t=t := by simp [clip,min_eq_right ht.2,max_eq_right ht.1]
  let B := fun u => ∫ t in (0:ℝ)..u, a (clip t)
  have dB (t : ℝ) : HasDerivAt B (a (clip t)) t := ((ac.comp_continuous cc mem).integral_hasStrictDerivAt 0 t).hasDerivAt
  let f := fun t => d t*Real.exp (-B t)
  have bc : Continuous B := continuous_iff_continuousAt.mpr fun t => (dB t).continuousAt
  have fc : ContinuousOn f (Icc 0 T) := dc.mul (Real.continuous_exp.comp bc.neg).continuousOn
  have anti : StrictAntiOn f (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) fc
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨q,neg,diff⟩ := forced t ht
    have df := (diff.mul (dB t).neg.exp).deriv
    change deriv f t=_ at df
    rw [df,fixed t ⟨ht.1.le,ht.2.le⟩]
    simp only [Pi.neg_apply]
    linarith only [mul_neg_of_neg_of_pos neg (Real.exp_pos (-B t))]
  have dec := anti (left_mem_Icc.mpr tp.le) (right_mem_Icc.mpr tp.le) tp
  change d T*Real.exp (-B T)<d 0*Real.exp (-B 0) at dec
  rw [zero,zero_mul] at dec
  exact neg_of_mul_neg_left dec (Real.exp_pos _).le

private theorem AffineFlightVariation.det_neg {P Q : ℝ[X]} {ε σ a h b : ℝ}
    {H : HalfFlight (field (P+C a*Q) ε) σ h b} (L : AffineFlightVariation H) (ep : 0<ε)
    (unit : σ*σ=1) (out : ∀ x≠0, 0<x*Q.eval x) :
    det2 (σ • fieldValue (field (P+C a*Q) ε) (H.path H.time)) (deriv (fun p => L.curve (p,H.time)) a)<0 := by
  let E := P+C a*Q
  let γ := fun t => L.curve (a,t)
  let V := fun z => σ • fieldValue (field E ε) z
  let v := fun t => V (γ t)
  let w := fun t => deriv (fun p => L.curve (p,t)) a
  let D := fun t => det2 (v t) (w t)
  let c := fun t => -σ*E.derivative.eval (γ t 0)
  have sm : ContDiff ℝ ∞ V := (Hilbert16.polynomialJacobian (field E ε)).1.const_smul σ
  have D' (t : ℝ) (ht : t∈L.times) :
      HasDerivAt D (c t*D t-ε*((γ t 0)*Q.eval (γ t 0))) t := by
    have vd := (sm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (L.solves t ht)
    have wd := L.variation t ht
    change HasDerivAt v (fderiv ℝ V (γ t) (v t)) t at vd
    change HasDerivAt w (fderiv ℝ V (γ t) (w t)+ ![-σ*Q.eval (γ t 0),0]) t at wd
    have jac (z : Plane) := oriented_jacobian E ε σ (γ t) z
    dsimp only at jac
    change ∀ z : Plane, fderiv ℝ V (γ t) z=_ at jac
    rw [jac] at vd wd
    convert! ((hasDerivAt_pi.mp vd 0).mul (hasDerivAt_pi.mp wd 1)).sub
      ((hasDerivAt_pi.mp vd 1).mul (hasDerivAt_pi.mp wd 0)) using 1
    simp only [D,c,det2,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]
    have v₁ : v t 1=σ*(-ε*(γ t 0)) := by simp [v,V]
    rw [v₁]
    linear_combination ε*(γ t 0)*Q.eval (γ t 0)*unit
  let I := Icc 0 H.time
  have curveCont : ContinuousOn γ I := fun t ht => (L.solves t (L.interval ht)).continuousAt.continuousWithinAt
  have coefCont : ContinuousOn c I := continuousOn_const.mul (E.derivative.continuous.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn curveCont))
  have start : D 0=0 := by simp [D,det2,w,L.initial]
  have neg := negative_linear_forcing H.time_pos coefCont (fun t ht => (D' t (L.interval ht)).continuousAt.continuousWithinAt)
    start (fun t ht => by
      have ref : γ t=H.path t := L.reference _ ⟨ht.1.le,ht.2.le⟩
      have notZero : γ t 0≠0 := by
        intro eq
        have side := H.side t ht
        rw [← ref,eq,mul_zero] at side
        exact side.false
      exact ⟨-(ε*((γ t 0)*Q.eval (γ t 0))),neg_lt_zero.mpr (mul_pos ep (out _ notZero)),
        by simpa only [sub_eq_add_neg] using D' t (L.interval ⟨ht.1.le,ht.2.le⟩)⟩)
  have atEnd := L.reference H.time (right_mem_Icc.mpr H.time_pos.le)
  simpa only [D,w,v,γ,V,atEnd,E] using neg

/-- A direction with `x Q(x)>0` has strictly positive response on the
right and strictly negative response on the left, including at multiple
matched cycles. -/
theorem HalfFlight.parameter_derivative_sign {P Q : ℝ[X]} {ε σ a h b : ℝ}
    (H : HalfFlight (field (P+C a*Q) ε) σ h b) (zero : (P+C a*Q).eval 0=0)
    (ep : 0<ε) (unit : σ*σ=1) (out : ∀ x≠0, 0<x*Q.eval x) :
    0<σ*deriv (fun p => lowerHit (field (P+C p*Q) ε) σ h) a := by
  let L := H.affineVariation.some
  let X := fun p => field (P+C p*Q) ε
  have nz : σ≠0 := by intro eq; simp [eq] at unit
  obtain ⟨B,T,_,time,_,clock,flights⟩ := continue_half X (affine_field_smooth P Q ε) H nz
    (by simp [X,zero,H.upper_pos.ne']) (by simp [X,zero,H.lower_neg.ne])
  let τ := fun p => T (p,h)
  have dτ : DifferentiableAt ℝ τ a := (clock.comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have bas : H.time∈L.times := L.interval (right_mem_Icc.mpr H.time_pos.le)
  have eq : (fun p => lowerHit (X p) σ h) =ᶠ[𝓝 a] fun p => L.curve (p,τ p) 1 := by
    have vary := (continuous_id.prodMk (continuous_const (y := h))).continuousAt.tendsto.eventually flights
    have times := dτ.continuousAt.tendsto.eventually (L.times_open.mem_nhds (show τ a∈L.times from (show τ a=H.time from time).symm ▸ bas))
    filter_upwards [vary,L.parameters_open.mem_nhds L.base,times] with p near here tnear
    obtain ⟨F,duration⟩ := near
    have id := L.agrees p here F F.time (right_mem_Icc.mpr F.time_pos.le) (duration ▸ tnear)
    rw [F.finish] at id
    change F.time=τ p at duration
    rw [← duration,id]
    exact lowerHit_eq F
  have atEnd := L.reference H.time (right_mem_Icc.mpr H.time_pos.le)
  have pt := L.solves H.time bas
  have stationary := stationary_coordinate_of_curve (L.smooth.contDiffAt ((L.parameters_open.prod L.times_open).mem_nhds
    (show (a,H.time)∈L.parameters ×ˢ L.times from ⟨L.base,bas⟩)) |>.differentiableAt (by simp)) pt time dτ 1
    (by simp [atEnd,H.finish])
  have derivEq := (stationary.congr_of_eventuallyEq eq).deriv
  have neg := L.det_neg ep unit out
  simp only [H.finish,det2,Pi.smul_apply,smul_eq_mul,field_x,field_y,axis_x,axis_y,zero,
    sub_zero,mul_zero,zero_mul] at neg
  change 0<σ*deriv (fun p => lowerHit (X p) σ h) a
  rw [derivEq]
  exact pos_of_mul_neg_right (a := b) (by linarith only [neg]) H.lower_neg.le

end SparseLienard
