module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialRateBounds
public import SparseLienard.MovingLevel
public import SparseLienard.RadialVariation

public section

/-! Persistence of a simple critical radius, its regular landing and a
regular old test when new polynomial powers tend to zero on the old
scale. The correction to the completed arc is evaluated at the moving
landing and floor. -/
noncomputable section
namespace SparseLienard
open Filter Set Polynomial MeasureTheory
open scoped Topology

theorem radialVariation_coefficients_tendsto {ι : Type*} {l : Filter ι}
    (g g₁ g₂ Q Q₁ Q₂ : ℝ[X]) {z w : ι → ℝ × ℝ} {v : ι → ℝ} {r : ℝ}
    (zl : Tendsto z l (𝓝 0)) (wl : Tendsto w l (𝓝 0)) (vl : Tendsto v l (𝓝 r)) :
    Tendsto (fun t => radialVariation (perturbedPolynomial g g₁ g₂ (z t))
      (perturbedPolynomial Q Q₁ Q₂ (w t)) (v t)) l (𝓝 (radialVariation g Q r)) := by
  let f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ) =>
    perturbedProfile g g₁ g₂ p.1 x*perturbedProfile Q.derivative Q₁.derivative Q₂.derivative p.2 x-
    perturbedProfile g.derivative g₁.derivative g₂.derivative p.1 x*perturbedProfile Q Q₁ Q₂ p.2 x
  have cont : Continuous f.uncurry := by unfold f Function.uncurry perturbedProfile; fun_prop
  have primitive := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := (0:ℝ)) cont
  have lim := primitive.continuousAt.tendsto.comp ((zl.prodMk_nhds wl).prodMk_nhds vl)
  simpa only [Function.comp_def,f,radialVariation,perturbedPolynomial_derivative,eval_sub,eval_mul,
    perturbedPolynomial_eval,perturbedProfile,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] using lim

/-- These are actual roots of the perturbed polynomial, its derivative
and the moving landing equation. The three Wronskian expressions are
the constituents of every old completed arc and fixed-height test. -/
theorem continued_old_arc {ι : Type*} {l : Filter ι} (E E₁ E₂ g g₁ g₂ Q Q₁ Q₂ : ℝ[X])
    {z w : ι → ℝ × ℝ} (zl : Tendsto z l (𝓝 0)) (wl : Tendsto w l (𝓝 0)) {c a v h : ℝ}
    (critical : E.derivative.eval c=0) (simple : E.derivative.derivative.eval c≠0)
    (land : E.eval a=E.eval c) (regular : E.derivative.eval a≠0)
    (tested : E.eval v=h) (vr : E.derivative.eval v≠0) :
    let F := fun t => perturbedPolynomial E E₁ E₂ (z t)
    let G := fun t => perturbedPolynomial g g₁ g₂ (z t)
    let W := fun t => perturbedPolynomial Q Q₁ Q₂ (w t)
    let U := fun t x => radialVariation (G t) (W t) x
    ∃ C A V : ι → ℝ, Tendsto C l (𝓝 c) ∧ Tendsto A l (𝓝 a) ∧ Tendsto V l (𝓝 v) ∧
      (∀ᶠ t in l, (F t).derivative.eval (C t)=0 ∧ (F t).derivative.derivative.eval (C t)*E.derivative.derivative.eval c>0 ∧
        (F t).eval (A t)=(F t).eval (C t) ∧ (F t).eval (V t)=h) ∧
      Tendsto (fun t => U t (V t)) l (𝓝 (radialVariation g Q v)) ∧
      Tendsto (fun t => U t (C t)) l (𝓝 (radialVariation g Q c)) ∧
      Tendsto (fun t => U t (A t)+(G t).eval (A t)*(W t).eval (C t)) l
        (𝓝 (radialVariation g Q a+g.eval a*Q.eval c)) := by
  obtain ⟨C,⟨A⟩⟩ := moving_floor_and_landing E E₁ E₂ critical simple land regular
  obtain ⟨V⟩ := moving_level_exists E E₁ E₂ (h := fun _ => h) contDiffAt_const tested vr
  have along {P P₁ P₂ : ℝ[X]} {b : ℝ × ℝ → ℝ} {u : ℝ} (M : MovingLevel P P₁ P₂ b u) :
      Tendsto (fun t => M.point (z t)) l (𝓝 u) := by
    simpa only [Function.comp_def,M.initial] using M.smooth.continuousAt.tendsto.comp zl
  have val (P P₁ P₂ : ℝ[X]) {z' : ι → ℝ × ℝ} {r : ι → ℝ} {v₀ : ℝ}
      (zlim : Tendsto z' l (𝓝 0)) (rlim : Tendsto r l (𝓝 v₀)) :
      Tendsto (fun t => (perturbedPolynomial P P₁ P₂ (z' t)).eval (r t)) l (𝓝 (P.eval v₀)) := by
    have eq := (perturbedProfile_smooth P P₁ P₂).continuous.continuousAt.tendsto.comp (zlim.prodMk_nhds rlim)
    simpa only [Function.comp_def,perturbedPolynomial_eval,perturbedProfile,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] using eq
  have curvature : ∀ᶠ t in l, 0<(perturbedPolynomial E.derivative.derivative E₁.derivative.derivative E₂.derivative.derivative (z t)).eval (C.point (z t))*E.derivative.derivative.eval c := by
    apply Filter.Tendsto.eventually_const_lt (mul_self_pos.mpr simple)
    exact (val E.derivative.derivative E₁.derivative.derivative E₂.derivative.derivative zl (along C)).mul_const (E.derivative.derivative.eval c)
  refine ⟨_,_,_,along C,along A,along V,?_,radialVariation_coefficients_tendsto _ _ _ _ _ _ zl wl (along V),
    radialVariation_coefficients_tendsto _ _ _ _ _ _ zl wl (along C),?_⟩
  · filter_upwards [zl.eventually C.hits,zl.eventually A.hits,zl.eventually V.hits,
      curvature] with t hitC hitA hitV sign
    simpa only [perturbedPolynomial_derivative,perturbedPolynomial_eval] using And.intro hitC (And.intro sign (And.intro hitA hitV))
  · exact (radialVariation_coefficients_tendsto _ _ _ _ _ _ zl wl (along A)).add
      ((val g g₁ g₂ zl (along A)).mul (val Q Q₁ Q₂ wl (along C)))

end SparseLienard
