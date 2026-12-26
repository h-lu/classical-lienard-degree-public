module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily
public import SparseLienard.CappedWeight
public import SparseLienard.RadialVariation

public section

/-! Exact dilation of the radial Wronskian integral and of the endpoint
correction on a completed arc. The radius may move with the scale. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter MeasureTheory
open scoped Topology

@[simp] theorem specialize_divX (F : ℝ[X][X]) (u : ℝ) :
    (specialize F u).divX=specialize F.divX u := by
  ext i
  simp only [specialize,coeff_divX,coeff_map]

theorem divX_eval_sub_axis (P : ℝ[X]) (x : ℝ) :
    x*P.divX.eval x=P.eval x-P.eval 0 := by
  have eq := congrArg (Polynomial.eval x) P.divX_mul_X_add
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at eq
  linarith only [eq]

theorem radialWeight_eq {E g : ℝ[X]} (spec : ∀ x, E.derivative.eval x=x*g.eval x) :
    E.derivative.divX=g := by
  have axis := spec 0
  simp only [zero_mul] at axis
  apply radial_weight_unique
  intro x
  rw [divX_eval_sub_axis,axis,sub_zero,spec]

theorem radialWeight_dilation {E N : ℝ[X]} {S A : ℝ} (sp : 0<S)
    (eq : ∀ x, E.eval (S*x)=A*N.eval x) (x : ℝ) :
    E.derivative.divX.eval (S*x)=(A/S^2)*N.derivative.divX.eval x := by
  have atAxis := derivative_dilation eq 0
  rw [mul_zero] at atAxis
  have both (y : ℝ) : y*(E.derivative.divX.comp (C S*X)).eval y =
      y*(C (A/S^2)*N.derivative.divX).eval y := by
    simp only [eval_comp,eval_mul,eval_C,eval_X]
    have l := divX_eval_sub_axis E.derivative (S*y)
    have r := divX_eval_sub_axis N.derivative y
    have d := derivative_dilation eq y
    field_simp
    rw [show y*S=S*y by ring]
    linear_combination S*l+d-atAxis-A*r
  have val := congrArg (Polynomial.eval x) (radial_weight_unique both)
  simpa using val

theorem radialVariation_dilation {g Q k W : ℝ[X]} {S a b : ℝ}
    (sg : ∀ x, g.eval (S*x)=a*k.eval x) (sw : ∀ x, Q.eval (S*x)=b*W.eval x) (r : ℝ) :
    radialVariation g Q (S*r)=a*b*radialVariation k W r := by
  let f := (g*Q.derivative-g.derivative*Q).eval
  let v := (k*W.derivative-k.derivative*W).eval
  have eq (x : ℝ) : S*f (S*x)=(a*b)*v x := by
    dsimp only [f,v]
    simp only [eval_sub,eval_mul,sg,sw]
    linear_combination (a*k.eval x)*derivative_dilation sw x-(b*W.eval x)*derivative_dilation sg x
  have integral := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := r) f S
  rw [smul_eq_mul,mul_zero] at integral
  change (∫ x in (0:ℝ)..S*r, f x)=(a*b)*(∫ x in (0:ℝ)..r, v x)
  rw [← integral,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun x _ => eq x)

theorem specialized_radialVariation_limit {ι : Type*} {l : Filter ι} (G W : ℝ[X][X])
    {u x : ι → ℝ} {r : ℝ} (ul : Tendsto u l (𝓝 0)) (xl : Tendsto x l (𝓝 r)) :
    Tendsto (fun i => radialVariation (specialize G (u i)) (specialize W (u i)) (x i)) l
      (𝓝 (radialVariation (specialize G 0) (specialize W 0) r)) := by
  let J := G*W.derivative-G.derivative*W
  let f := fun z x : ℝ => (specialize J z).eval x
  have c : Continuous f.uncurry := (specialize_smooth J).continuous
  have prim := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := (0:ℝ)) c
  have lim := prim.continuousAt.tendsto.comp (ul.prodMk_nhds xl)
  simpa only [Function.comp_def,f,J,radialVariation,specialize_mul,specialize_sub,← specialize_derivative] using lim

end SparseLienard
