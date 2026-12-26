module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEstimates

@[expose] public section

/-! The derivative with respect to the prescribed height is obtained from
finite two-graph transport, followed by two limits of actual integrals. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

/-- The divided difference coefficient of the inward equation. -/
def inwardTransportDensity (q y z : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε*x/((q x-y x)*(q x-z x))

theorem IncomingGraph.transportDensity_continuousOn {q y z : ℝ → ℝ} {ε h k : ℝ}
    (Y : IncomingGraph q ε h y) (Z : IncomingGraph q ε k z) (qc : ContinuousOn q (Ici 0)) :
    ContinuousOn (inwardTransportDensity q y z ε) (Ici 0) :=
  (continuousOn_const.mul continuousOn_id).div ((qc.sub Y.graph.continuous).mul (qc.sub Z.graph.continuous))
    (fun x hx => mul_ne_zero (sub_pos.mpr (Y.graph.below x hx)).ne' (sub_pos.mpr (Z.graph.below x hx)).ne')

/-- On a common power tail the divided-difference density is integrable
all the way to infinity, including on the diagonal. -/
theorem IncomingGraph.transportDensity_integrable {q y z : ℝ → ℝ} {ε c d K h k : ℝ}
    (Y : IncomingGraph q ε h y) (Z : IncomingGraph q ε k z) (qc : ContinuousOn q (Ici 0))
    (he : 0≤ε) (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ q x) :
    IntegrableOn (inwardTransportDensity q y z ε) (Ioi 0) := by
  have con := Y.transportDensity_continuousOn Z qc
  obtain ⟨R,large⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height hc (by linarith : 0<d) (max h (k+1))))).exists_forall_of_atTop
  have pos := (large R le_rfl).1
  rw [← Ioc_union_Ioi_eq_Ioi pos.le]
  apply IntegrableOn.union ((con.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have powInt := integrableOn_Ioi_rpow_of_lt (by linarith : 1-d < -1) pos
  apply (powInt.const_mul (2*ε/c)).mono' ((con.mono (show Ioi R ⊆ Ici 0 from fun _ hx => pos.le.trans hx.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  obtain ⟨xp,kx,grow⟩ := large x hx.le
  have low := tail x kx
  have ly := Y.le_height he xp.le
  have lz := Z.le_height he xp.le
  have gp := sub_pos.mpr (Y.graph.below x xp.le)
  have gq := sub_pos.mpr (Z.graph.below x xp.le)
  have xpwr := Real.rpow_pos_of_pos xp d
  have denom : c*x^d ≤ 2*((q x-y x)*(q x-z x)) := by
    have left : c*x^d ≤ 2*(q x-y x) := by linarith [le_max_left h (k+1)]
    have right : 1 ≤ q x-z x := by
      by_cases hk : 0 ≤ k+1
      · linarith [le_max_right h (k+1)]
      · linarith [mul_pos hc xpwr]
    exact left.trans (by nlinarith only [mul_le_mul_of_nonneg_left right gp.le])
  rw [Real.norm_eq_abs,inwardTransportDensity,abs_of_nonneg (div_nonneg (mul_nonneg he xp.le) (mul_pos gp gq).le)]
  change ε*x/((q x-y x)*(q x-z x)) ≤ 2*ε/c*x^(1-d)
  rw [Real.rpow_sub xp, Real.rpow_one]
  calc
    _ ≤ 2*(ε*x)/(c*x^d) := by
      apply (div_le_div_iff₀ (mul_pos gp gq) (mul_pos hc xpwr)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left denom (mul_nonneg he xp.le)]
    _ = _ := by ring

/-- Exact two-height transport, with the terminal cut sent to infinity. -/
theorem IncomingGraph.intercept_transport {q y z : ℝ → ℝ} {ε c d K h k : ℝ}
    (Y : IncomingGraph q ε h y) (Z : IncomingGraph q ε k z) (qc : ContinuousOn q (Ici 0))
    (he : 0≤ε) (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ q x) :
    y 0-z 0=(h-k)*Real.exp (-(∫ x in Ioi 0, inwardTransportDensity q y z ε x)) := by
  let A := inwardTransportDensity q y z ε
  have lim := intervalIntegral_tendsto_integral_Ioi 0 (Y.transportDensity_integrable Z qc he hc hd tail)
    (tendsto_id (α := ℝ) (x := atTop))
  have finite : ∀ᶠ b : ℝ in atTop, y b-z b=(y 0-z 0)*Real.exp (∫ x in (0:ℝ)..b, A x) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (Y.graph.mono Icc_subset_Ici_self).transport hb (qc.mono Icc_subset_Ici_self)
      (Z.graph.mono Icc_subset_Ici_self)
  have id := tendsto_nhds_unique_of_eventuallyEq (Y.atInfinity.sub Z.atInfinity)
    (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp lim)) finite
  rw [id,Real.exp_neg,mul_inv_cancel_right₀ (Real.exp_ne_zero _)]

/-- The incoming intercept has the strictly positive derivative stated in
Lemma 2.3(iv). Its integral is a convergent integral on the full radial ray. -/
theorem IncomingFamily.intercept_hasDerivAt {q : ℝ → ℝ} {ε c d K : ℝ}
    (F : IncomingFamily q ε) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε)
    (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ q x) (h : ℝ) :
    HasDerivAt F.intercept (Real.exp (-(∫ x in Ioi 0, ε*x/(q x-F.curve h x)^2))) h := by
  let A := fun k => inwardTransportDensity q (F.curve k) (F.curve h) ε
  let H := h+1
  let B := inwardTransportDensity q (F.curve H) (F.curve H) ε
  have cont (k : ℝ) := (F.solves k).transportDensity_continuousOn (F.solves h) qc
  have Bint := (F.solves H).transportDensity_integrable (F.solves H) qc he hc hd tail
  have hcvar (x : ℝ) (hx : 0≤x) : Continuous (fun k => F.curve k x) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (F.solves a).contract_height he qc (F.solves b) hx
  have Hbig : h<H := by dsimp [H]; linarith
  have limit : Tendsto (fun k => ∫ x in Ioi 0, A k x) (𝓝 h) (𝓝 (∫ x in Ioi 0, A h x)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact .of_forall fun k => ((cont k).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Iio_mem_nhds Hbig] with k hk
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      have xpos : 0<x := hx
      have gp (a : ℝ) := sub_pos.mpr ((F.solves a).graph.below x xpos.le)
      have le (a : ℝ) (ah : a<H) := sub_le_sub_left ((F.solves a).strict_order qc (F.solves H) ah xpos.le).le (q x)
      dsimp only [A,inwardTransportDensity,B]
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg he xpos.le) (mul_pos (gp k) (gp h)).le)]
      exact div_le_div_of_nonneg_left (mul_nonneg he xpos.le) (mul_pos (gp H) (gp H))
        (mul_le_mul (le k hk) (le h Hbig) (gp H).le (gp k).le)
    · exact Bint
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      have xpos : 0<x := hx
      have nz := (sub_pos.mpr ((F.solves h).graph.below x xpos.le)).ne'
      exact tendsto_const_nhds.div ((tendsto_const_nhds.sub (hcvar x xpos.le).continuousAt.tendsto).mul_const
        (q x-F.curve h x)) (mul_ne_zero nz nz)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have lim : Tendsto (fun k => Real.exp (-(∫ x in Ioi 0, A k x))) (𝓝[≠] h)
      (𝓝 (Real.exp (-(∫ x in Ioi 0, A h x)))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp limit.neg).mono_left nhdsWithin_le_nhds
  have eq : slope F.intercept h =ᶠ[𝓝[≠] h] fun k => Real.exp (-(∫ x in Ioi 0, A k x)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [slope_def_field, IncomingFamily.intercept, IncomingFamily.intercept,
      (F.solves k).intercept_transport (F.solves h) qc he hc hd tail]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hk)
  simpa only [A,inwardTransportDensity,pow_two,Function.comp_apply] using lim.congr' eq.symm

end SparseLienard
