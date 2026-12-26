module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RegularSamples
public import ClassicalLienard.WellUpperRate
import all ClassicalLienard.WellUpperRate

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open private radial_derivative transfer_cross from ClassicalLienard.WellUpperRate

theorem eventually_above_critical {Q : ℝ[X]} (nonconstant : Q.natDegree≠0) :
    ∀ᶠ T : ℝ in atTop, ∀ z>0, Q.derivative.eval z=0 → Q.eval z<T := by
  obtain ⟨B,upper⟩ := ((finite_setOfPred_isRoot (derivative_ne_zero.mpr nonconstant)).image Q.eval).bddAbove
  filter_upwards [eventually_gt_atTop B] with T ht x _ root
  exact (upper ⟨x,root,rfl⟩).trans_lt ht

/-- At a common high reference the two actual gap rates can be read
directly from the radial polynomial, including all its folds. Only the
first crossing of the sample needs to be transverse. -/
theorem core_intrinsic_rates {P Q : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (degree : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y T r : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (profile : ∀ z, Q.eval z=P.eval (σ*z)) (A : FirstCrossing Q 1 Y r)
    (critical : ∀ z>0, Q.derivative.eval z=0 → Q.eval z<T) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalUpperGap P η σ T Y p)) coreFilter
      (𝓝 (upperCostAt Q Q.derivative.divX Y)) ∧
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (incomingCost Q Q.derivative.divX Y)) := by
  have q0 : Q.eval 0=0 := by simpa using (profile 0).trans (by simp [zero])
  have qd : Q.derivative.eval 0=0 := by rw [radial_derivative profile]; simp [slope]
  have w (x : ℝ) : x*Q.derivative.divX.eval x=σ*P.derivative.eval (σ*x) := by
    rw [divX_eval_sub_axis,qd,sub_zero,radial_derivative profile]
  obtain ⟨K,far⟩ := even_polynomial_tail (P:=P) rfl even top side
  have grow : Tendsto Q.eval atTop atTop := by
    rw [funext profile]
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,far⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  have rt : RegularLevel Q T := fun z zp hit dz => (critical z zp dz).ne hit
  have b := rt.first q0 grow (yp.trans yt)
  have convertCross {h a : ℝ} (first : FirstCrossing Q 1 h a) : FirstCrossing P σ h a :=
    transfer_cross profile first.radius (by simpa using first.hit) (by simpa using first.before) (by simpa using first.slope)
  obtain ⟨R,vr,under,above⟩ := reference_cut q0 grow yp yt critical
  have rp := (largest_entry_spec q0 grow yp).1.trans vr
  have before : R<firstEntry Q T := by
    by_contra! ge
    have atB : Q.eval (firstEntry Q T)=T := by simpa using b.hit
    exact (under _ ⟨b.radius.le,ge⟩).ne atB
  have dp : 0<(T-Y)/2 := half_pos (sub_pos.mpr yt)
  have rates := core_buffered_rates (P:=P) (g:=Q.derivative.divX) zero slope degree even top ep side yp yt
    (convertCross A) (convertCross b) rp before dp (fun z hz => (profile z) ▸ above z hz) w
  have cuts := retained_costs_at_cut (g:=Q.derivative.divX) q0 grow yp A dp above
  dsimp only at rates
  rw [← funext profile,cuts.1,cuts.2] at rates
  simpa only [upperCostAt,A.firstEntry_eq] using rates

end ClassicalLienard

