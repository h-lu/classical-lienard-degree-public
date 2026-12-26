module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ReferenceTurnAction
public import SparseLienard.PairedReturnDerivative
public import SparseLienard.OrderedReturnPrefix
public import SparseLienard.PreparationDilation

@[expose] public section

/-! A strict comparison of the two physical divergence integrals gives
a hyperbolic reference cycle and strict tests on both sides of its launch. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory Hilbert16Target
open scoped Topology
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 850000

theorem HalfFlight.sideAction_rescale {P : ℝ[X]} {ε σ h b A V : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ap : 0<A) (vp : 0<V) :
    sideAction (F.rescale ap vp)=sideAction F := by
  let c := V/A
  have cp : 0<c := div_pos vp ap
  let f := fun t => σ*P.derivative.eval (F.path t 0)
  change (∫ t in (0:ℝ)..F.time/c, σ*(rescaled P A V).derivative.eval (A*F.path (c*t) 0))=∫ t in (0:ℝ)..F.time, f t
  have eq (t : ℝ) : σ*(rescaled P A V).derivative.eval (A*F.path (c*t) 0)=c*f (c*t) := by
    rw [derivative_rescaled_eval,mul_div_cancel_left₀ _ ap.ne']; dsimp [c,f]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]
  have ch := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := F.time/c) f c
  simpa only [smul_eq_mul,mul_zero,mul_div_cancel₀ _ cp.ne'] using ch

/-- Comparison at the two actual flights sharing the prescribed negative axis hit. -/
def ReferenceActionOrder (P : ℝ[X]) (ε H ω : ℝ) : Prop :=
  ∀ {h : ℝ} (F : HalfFlight (field P ε) 1 h (-H)) (G : HalfFlight (field P ε) (-1) h (-H)),
    0<ω*(sideAction G-sideAction F)

theorem shared_reference_signs {P : ℝ[X]} {h H ω : ℝ} (F : HalfFlight (field P 1) 1 h (-H))
    (G : HalfFlight (field P 1) (-1) h (-H)) (zero : P.eval 0=0) (compare : 0<ω*(sideAction G-sideAction F)) :
    (∃ O : Set Plane, HyperbolicLimitCycle (field P 1) O ∧ O∩upperAxis={axis h}) ∧
    (∀ᶠ x : ℝ in 𝓝[<] h, SignedOrdinaryHits P x (-ω)) ∧
    (∀ᶠ x : ℝ in 𝓝[>] h, SignedOrdinaryHits P x ω) := by
  have actions : sideAction F≠sideAction G := by intro eq; simp [eq] at compare
  have reverse := shared_lower_upper_derivative F G zero
  have Hpos : 0<H := neg_neg_iff_pos.mp F.lower_neg
  have simple : deriv (fun w => ((lowerHit (field (-P) 1) 1 w)^2-(lowerHit (field (-P) 1) (-1) w)^2)/2) H≠0 := by
    rw [reverse.deriv]; exact mul_ne_zero Hpos.ne' (sub_ne_zero.mpr fun eq => actions (Real.exp_injective eq))
  refine ⟨hyperbolic_of_shared_lower_derivative F G zero simple,?_⟩
  have side {σ : ℝ} (S : HalfFlight (field P 1) σ h (-H)) (nz : σ≠0) :
      HasDerivAt (lowerHit (field P 1) σ) ((h/(-H))*Real.exp (-sideAction S)) h := by
    simpa only [sideAction,neg_mul,intervalIntegral.integral_neg] using S.lower_derivative nz zero
  let g := fun x => ω*sectionDisplacement P x
  have df := (((side F one_ne_zero).sub (side G (by norm_num))).const_mul ω)
  have neg : ω*((h/(-H))*Real.exp (-sideAction F)-(h/(-H))*Real.exp (-sideAction G))<0 := by
    rw [← mul_sub,← mul_left_comm]
    apply mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg F.upper_pos F.lower_neg)
    rcases mul_pos_iff.mp compare with s|s
    · exact mul_pos s.1 (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [s.2])))
    · exact mul_pos_of_neg_of_neg s.1 (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith only [s.2])))
  have deriv := hasDerivAt_iff_tendsto_slope_left_right.mp df
  have atMark : g h=0 := by simp [g,sectionDisplacement,lowerHit_eq F,lowerHit_eq G]
  obtain ⟨_,_,_,_,nearR⟩ := actual_half_germ zero one_ne_zero F
  obtain ⟨_,_,_,_,nearL⟩ := actual_half_germ zero (by norm_num) G
  have left : ∀ᶠ x : ℝ in 𝓝[<] h, slope g h x<0 := deriv.1.eventually_lt_const neg
  have right : ∀ᶠ x : ℝ in 𝓝[>] h, slope g h x<0 := deriv.2.eventually_lt_const neg
  constructor
  · filter_upwards [left,nearR.filter_mono nhdsWithin_le_nhds,nearL.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x sl ⟨R,_⟩ ⟨L,_⟩ hx
    rw [slope_def_field,atMark,sub_zero] at sl
    have hit := ((div_neg_iff.mp sl).resolve_right (fun v => (sub_neg.mpr hx).not_gt v.2)).1
    exact ⟨_,_,⟨L⟩,⟨R⟩,by dsimp only [g,sectionDisplacement] at hit; linarith only [hit]⟩
  · filter_upwards [right,nearR.filter_mono nhdsWithin_le_nhds,nearL.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x sl ⟨R,_⟩ ⟨L,_⟩ hx
    rw [slope_def_field,atMark,sub_zero] at sl
    have hit := ((div_neg_iff.mp sl).resolve_left (fun v => (sub_pos.mpr hx).not_gt v.2)).1
    exact ⟨_,_,⟨L⟩,⟨R⟩,by dsimp only [g,sectionDisplacement] at hit; linarith only [hit]⟩

theorem shared_hit_signs {P : ℝ[X]} {h b c ω : ℝ} (F : HalfFlight (field P 1) 1 h b)
    (G : HalfFlight (field P 1) (-1) h c) (same : b=c) (zero : P.eval 0=0)
    (compare : 0<ω*(sideAction G-sideAction F)) :
    (∃ O : Set Plane, HyperbolicLimitCycle (field P 1) O ∧ O∩upperAxis={axis h}) ∧
    (∀ᶠ x : ℝ in 𝓝[<] h, SignedOrdinaryHits P x (-ω)) ∧ (∀ᶠ x : ℝ in 𝓝[>] h, SignedOrdinaryHits P x ω) := by
  subst c
  obtain ⟨H,rfl⟩ : ∃ H : ℝ, -H=b := ⟨-b,neg_neg _⟩
  exact shared_reference_signs F G zero compare

end SparseLienard
