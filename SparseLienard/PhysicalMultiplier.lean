module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CanonicalHit
public import SparseLienard.Envelope

public section

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped Topology ContDiff

/-- A single physical half determines the smooth canonical lower hit and
a smooth local clock realizing that hit. -/
theorem actual_half_germ {P : Polynomial ℝ} {ε σ a b : ℝ} (zero : P.eval 0 = 0)
    (nz : σ ≠ 0) (H : HalfFlight (field P ε) σ a b) :
    ∃ τ : ℝ → ℝ, τ a = H.time ∧ ContDiffAt ℝ 1 τ a ∧
      ContDiffAt ℝ 1 (lowerHit (field P ε) σ) a ∧
      RealizesHalfNear (field P ε) σ a (lowerHit (field P ε) σ) τ := by
  let X := field P ε
  have smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue X z.2) :=
    (Hilbert16.polynomialJacobian X).1.comp contDiff_snd
  have dep : fieldValue X (axis a) 0 ≠ 0 := by simp [X,zero,H.upper_pos.ne']
  have arr : fieldValue X (axis b) 0 ≠ 0 := by simp [X,zero,H.lower_neg.ne]
  obtain ⟨B,T,_,t₀,dB,dT,flights⟩ := continue_half (fun _ : ℝ => X) smooth
    (p := 0) H nz dep arr
  let i := fun h : ℝ => ((0:ℝ),h)
  have di : ContDiffAt ℝ 1 i a := contDiffAt_const.prodMk contDiffAt_id
  have near := di.continuousAt.tendsto.eventually flights
  have eq : lowerHit X σ =ᶠ[𝓝 a] B ∘ i := by
    filter_upwards [near] with h hh
    obtain ⟨G,_⟩ := hh
    exact lowerHit_eq G
  refine ⟨T ∘ i,t₀,dT.comp a di,(dB.comp a di).congr_of_eventuallyEq eq,?_⟩
  filter_upwards [near,eq] with h hh same
  rw [same]
  exact hh

/-- Reversing the actual flight provides a differentiable local left
inverse, so the derivative of an actual transverse half-return never vanishes. -/
theorem actual_half_deriv_ne_zero {P : Polynomial ℝ} {ε σ a b : ℝ} (zero : P.eval 0 = 0)
    (nz : σ ≠ 0) (H : HalfFlight (field P ε) σ a b) :
    deriv (lowerHit (field P ε) σ) a ≠ 0 := by
  let f := lowerHit (field P ε) σ
  let g := lowerHit (field (-P) ε) σ
  obtain ⟨_,_,_,df,near⟩ := actual_half_germ zero nz H
  obtain ⟨G,_,_⟩ := H.exists_flip
  obtain ⟨_,_,_,dg,_⟩ := actual_half_germ (show (-P).eval 0 = 0 by simp [zero]) nz G
  have idNear : (fun h : ℝ => -h) =ᶠ[𝓝 a] g ∘ (fun h => -f h) := by
    filter_upwards [near] with h hh
    obtain ⟨K,_⟩ := hh
    obtain ⟨K',_,_⟩ := K.exists_flip
    exact (lowerHit_eq K').symm
  have inverse : HasDerivAt g (deriv g (-b)) (-f a) := by
    rw [show f a = b from lowerHit_eq H]
    exact (dg.differentiableAt (by simp)).hasDerivAt
  have forward : HasDerivAt f (deriv f a) a := (df.differentiableAt (by simp)).hasDerivAt
  have eq := ((inverse.comp a forward.neg).congr_of_eventuallyEq idNear).unique (hasDerivAt_id a).neg
  intro h
  change deriv f a = 0 at h
  simp [h] at eq

/-- The paper's multiplier ratio for two actual matched half-flights.
All differentiability, time-germ and denominator conditions follow from
the physical reference flights themselves. -/
theorem multiplier_of_actual_halves {P : Polynomial ℝ} {ε a b : ℝ} (zero : P.eval 0 = 0)
    (r : HalfFlight (field P ε) 1 a b) (l : HalfFlight (field P ε) (-1) a b) :
    let p := lowerHit (field P ε) 1
    let m := lowerHit (field P ε) (-1)
    ∃ β : ℝ → Plane, PeriodicSolution (field P ε) β (r.time+l.time) ∧ β 0 = axis a ∧
      range β ∩ upperAxis = {axis a} ∧
      Real.exp (∫ t in (0:ℝ)..(r.time+l.time), divergence (field P ε) (β t)) = deriv p a / deriv m a ∧
      (deriv p a ≠ deriv m a → HyperbolicLimitCycle (field P ε) (range β)) := by
  obtain ⟨tr,tR,str,sr,R⟩ := actual_half_germ zero one_ne_zero r
  obtain ⟨tl,tL,stl,sl,L⟩ := actual_half_germ zero (neg_ne_zero.mpr one_ne_zero) l
  have h := cycle_of_matched_half_returns zero R L sr sl str stl
    ((lowerHit_eq r).trans (lowerHit_eq l).symm) (actual_half_deriv_ne_zero zero (by norm_num) l)
  simpa only [tR,tL] using h

end SparseLienard
