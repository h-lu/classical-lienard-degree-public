module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingIntercept
public import SparseLienard.CoordinateChange

public section

/-! Diagonal scaling of the two objects on opposite sides of tail balance:
the ordinary limit and all prescribed-height incoming intercepts. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem IncomingGraph.rescale {q y : ℝ → ℝ} {ε h A B : ℝ} (Y : IncomingGraph q ε h y)
    (ha : 0<A) (hb : 0<B) :
    IncomingGraph (fun x => B*q (x/A)) (ε*(B/A)^2) (B*h) (fun x => B*y (x/A)) := by
  have into (x : ℝ) (hx : x ∈ Ici 0) : x/A ∈ Ici 0 := div_nonneg hx ha.le
  refine ⟨⟨continuousOn_const.mul (Y.graph.continuous.comp (continuous_id.div_const _).continuousOn into),
    fun x hx => mul_lt_mul_of_pos_left (Y.graph.below _ (into x hx)) hb,?_⟩,?_⟩
  · intro x hx
    rw [interior_Ici] at hx
    have pos : 0<x/A := div_pos hx ha
    have dy := Y.graph.equation (x/A) (by rwa [interior_Ici])
    convert! ((dy.comp x ((hasDerivAt_id x).div_const A)).const_mul B) using 1
    field_simp [ha.ne',hb.ne',(sub_pos.mpr (Y.graph.below _ pos.le)).ne']
  · exact (Y.atInfinity.comp (tendsto_id.atTop_div_const ha)).const_mul B

theorem rescaled_double_zero {P : ℝ[X]} (divisible : X^2 ∣ P) (A B : ℝ) : X^2 ∣ rescaled P A B := by
  obtain ⟨Q,rfl⟩ := divisible
  refine ⟨C B*C A⁻¹^2*Q.comp (C A⁻¹*X),?_⟩
  simp only [rescaled,mul_comp,pow_comp,X_comp]; ring

theorem rescaled_power_tail {P : ℝ[X]} {σ c d K A B : ℝ} (ha : 0<A) (hb : 0<B)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) :
    ∀ x≥max 0 (A*K), B*c/A^d*x^d ≤ (rescaled P A B).eval (σ*x) := by
  intro x hx
  have x0 := (le_max_left 0 (A*K)).trans hx
  have xK : K≤x/A := (le_div_iff₀ ha).mpr (by linarith only [(le_max_right 0 (A*K)).trans hx])
  have bound := mul_le_mul_of_nonneg_left (tail _ xK) hb.le
  rw [Real.div_rpow x0 ha.le] at bound
  rw [eval_rescaled,show σ*x/A=σ*(x/A) by ring]
  exact (show B*c/A^d*x^d=B*(c*(x^d/A^d)) by ring).le.trans bound

/-- Ordinary hits and hence their infinite-launch limit transform with
the vertical scale, on the actual clock of the rescaled field. -/
theorem ordinaryLimit_rescale {P : ℝ[X]} {ε σ c d K A B : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2≤d) (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x))
    (ha : 0<A) (hb : 0<B) :
    ordinaryLimit (rescaled P A B) (ε*(B/A)^2) σ = B*ordinaryLimit P ε σ := by
  have base := ordinary_return_limit divisible he unit hc hd tail
  have scaled := ordinary_return_limit (rescaled_double_zero divisible A B) (mul_pos he (sq_pos_of_pos (div_pos hb ha)))
    unit (div_pos (mul_pos hb hc) (Real.rpow_pos_of_pos ha _)) hd (rescaled_power_tail ha hb tail)
  have eq : ∀ᶠ h : ℝ in atTop, lowerHit (field (rescaled P A B) (ε*(B/A)^2)) σ (B*h) =
      B*lowerHit (field P ε) σ h := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h pos
    exact lowerHit_eq ((base.1 h pos).some.rescale ha hb)
  exact tendsto_nhds_unique_of_eventuallyEq (scaled.2.1.comp (tendsto_id.const_mul_atTop hb))
    (base.2.1.const_mul B) eq

/-- Scaling an entire infinite incoming graph agrees on every radius with
the independently constructed graph for the rescaled polynomial. -/
theorem incoming_rescale_eqOn {P : ℝ[X]} {ε σ A B : ℝ}
    (F : IncomingFamily (fun x => P.eval (σ*x)) ε)
    (G : IncomingFamily (fun x => (rescaled P A B).eval (σ*x)) (ε*(B/A)^2))
    (he : 0≤ε) (ha : 0<A) (hb : 0<B) (h : ℝ) :
    EqOn (G.curve (B*h)) (fun x => B*F.curve h (x/A)) (Ici 0) := by
  apply (G.solves (B*h)).unique (mul_nonneg he (sq_nonneg _))
    ((rescaled P A B).continuous.comp (continuous_const.mul continuous_id)).continuousOn
  change IncomingGraph (fun x : ℝ => (rescaled P A B).eval (σ*x)) _ _ _
  simpa only [eval_rescaled,mul_div_assoc] using (F.solves h).rescale ha hb

end SparseLienard
