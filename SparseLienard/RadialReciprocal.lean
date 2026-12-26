module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.NegativeDepthReturn
public import SparseLienard.DepthConvergence

@[expose] public section

/-! Reciprocal radial mass below the entire profile and its uniform
control under a lower-degree monomial perturbation. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology

def radialMass (q : ℝ → ℝ) (k : ℝ) := ∫ r in Ioi (0:ℝ), r/(q r-k)

theorem radialMass_integrable {q : ℝ → ℝ} (qc : Continuous q) {k c d K : ℝ}
    (kn : k≤0) (above : ∀ r≥0, k<q r) (cp : 0<c) (dp : 2<d)
    (tail : ∀ r≥K, c*r^d≤q r) : IntegrableOn (fun r => r/(q r-k)) (Ioi (0:ℝ)) := by
  let R := max 1 K
  have rp : 0<R := zero_lt_one.trans_le (le_max_left ..)
  have cont : ContinuousOn (fun r => r/(q r-k)) (Ici (0:ℝ)) :=
    continuousOn_id.div (qc.sub continuous_const).continuousOn (fun r hr => (sub_pos.mpr (above r hr)).ne')
  rw [← Ioc_union_Ioi_eq_Ioi rp.le]
  refine (cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.union ?_
  apply ((integrableOn_Ioi_rpow_of_lt (show 1-d < -1 by linarith) rp).const_mul c⁻¹).mono'
    (measurable_id.div (qc.measurable.sub measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := R))] with r hr
  have xr : 0<r := rp.trans hr
  have pos := mul_pos cp (Real.rpow_pos_of_pos xr d)
  change |r/(q r-k)|≤c⁻¹*r^(1-d)
  rw [abs_of_pos (div_pos xr (sub_pos.mpr (above _ xr.le))),Real.rpow_sub xr,Real.rpow_one]
  apply (div_le_div_of_nonneg_left xr.le pos (show c*r^d≤q r-k by linarith only [tail r ((le_max_right ..).trans hr.le),kn])).trans_eq
  field_simp

theorem relative_monomial_below {q : ℝ → ℝ} (qc : Continuous q) {m : ℕ} {k c d K : ℝ}
    (kn : k≤0) (above : ∀ r≥0, k<q r) (cp : 0<c) (sub : (m:ℝ)≤d)
    (tail : ∀ r≥K, c*r^d≤q r) : ∃ M>0, ∀ r≥(0:ℝ), r^m≤M*(q r-k) := by
  let R := max 1 K
  have cont : ContinuousOn (fun r : ℝ => r^m/(q r-k)) (Icc 0 R) :=
    (continuous_id.pow m).continuousOn.div (qc.sub continuous_const).continuousOn (fun r hr => (sub_pos.mpr (above r hr.1)).ne')
  obtain ⟨D,core⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  let M := max D c⁻¹
  refine ⟨M,(inv_pos.mpr cp).trans_le (le_max_right ..),fun r rp => ?_⟩
  have den := sub_pos.mpr (above r rp)
  rcases le_total r R with low|high
  · exact (div_le_iff₀ den).mp ((le_abs_self _).trans ((core r ⟨rp,low⟩).trans (le_max_left ..)))
  · have large : 1≤r := (le_max_left ..).trans high
    have mon : r^m≤r^d := by simpa using Real.rpow_le_rpow_of_exponent_le large sub
    apply mon.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right D c⁻¹) den.le)
    rw [← div_eq_inv_mul,le_div_iff₀ cp]
    linarith only [tail r ((le_max_right ..).trans high),kn]

end SparseLienard
