module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialReciprocal

public section

/-! First-order intercept loss at a prescribed level below a varying
polynomial profile. The estimate is for an actual incoming graph. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

theorem incoming_mass_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {q f : ℝ → ℝ} (qc : Continuous q) (fc : Continuous f) {k μ c d K M : ℝ}
    (kn : k≤0) (km : k<μ) (floor : ∀ r≥0, μ≤q r) (cp : 0<c) (dp : 2<d)
    (tail : ∀ r≥K, c*r^d≤q r) (rel : ∀ r≥0, |f r|≤M*(q r-k))
    {δ ε : ι → ℝ} (param : Tendsto δ l (𝓝 0)) (strength : Tendsto ε l (𝓝 0))
    (pos : ∀ᶠ i in l, 0<ε i) {y : ι → ℝ → ℝ}
    (graphs : ∀ᶠ i in l, IncomingGraph (fun r => q r+δ i*f r) (ε i) k (y i)) :
    Tendsto (fun i => (k-y i 0)/ε i) l (𝓝 (radialMass q k)) := by
  let W := fun i r => q r+δ i*f r
  let J := fun i => radialMass (W i) k
  have above (r : ℝ) (rp : 0≤r) : k<q r := km.trans_le (floor r rp)
  have mass := radialMass_integrable qc kn above cp dp tail
  have small : ∀ᶠ i in l, |δ i| * M<1/2 := by
    apply (param.abs.mul_const M).eventually_lt_const
    norm_num
  have bound {i : ι} (sm : |δ i| * M<1/2) {r : ℝ} (rp : 0≤r) : (q r-k)/2≤W i r-k := by
    obtain ⟨low,_⟩ := abs_le.mp (show |δ i*f r|≤(q r-k)/2 by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (rel r rp) (abs_nonneg _)).trans (by
        linarith only [mul_le_mul_of_nonneg_right sm.le (sub_pos.mpr (above r rp)).le]))
    dsimp [W]; linarith only [low]
  have cap {i : ι} (sm : |δ i| * M<1/2) {r : ℝ} (rp : 0≤r) : |r/(W i r-k)|≤2*(r/(q r-k)) := by
    have den := half_pos (sub_pos.mpr (above r rp))
    rw [abs_of_nonneg (div_nonneg rp (den.trans_le (bound sm rp)).le)]
    apply (div_le_div_of_nonneg_left rp den (bound sm rp)).trans_eq
    field_simp [(sub_pos.mpr (above r rp)).ne']
  have meas (i : ι) : Measurable (fun r => r/(W i r-k)) :=
    measurable_id.div ((qc.add (fc.const_mul _)).sub continuous_const).measurable
  have jc : Tendsto J l (𝓝 (radialMass q k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r => 2*(r/(q r-k)))
    · exact .of_forall fun i => (meas i).aestronglyMeasurable
    · filter_upwards [small] with i sm
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      exact cap sm (show 0<r from hr).le
    · exact mass.const_mul _
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      have conv := ((tendsto_const_nhds (x := q r)).add (param.mul_const (f r))).sub_const k
      have den : Tendsto (fun i => W i r-k) l (𝓝 (q r-k)) := by simpa only [W,zero_mul,add_zero] using conv
      exact (tendsto_const_nhds (x := r)).div den (sub_pos.mpr (above r (show 0<r from hr).le)).ne'
  let gap := (μ-k)/2
  have gp : 0<gap := half_pos (sub_pos.mpr km)
  have err : Tendsto (fun i => ε i*(J i)^2/gap) l (𝓝 0) := by simpa using (strength.mul (jc.pow 2)).div_const gap
  have est : ∀ᶠ i in l, J i-ε i*(J i)^2/gap≤(k-y i 0)/ε i ∧ (k-y i 0)/ε i≤J i := by
    filter_upwards [small,graphs,pos] with i sm g ep
    have int : IntegrableOn (fun r => r/(W i r-k)) (Ioi 0) := by
      apply (mass.const_mul 2).mono' (meas i).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      exact cap sm (show 0<r from hr).le
    have Y : IncomingGraph (W i) (ε i) (-(-k)) (y i) := by simpa [W] using g
    have h := Y.negative_depth_error (m := gap) ep.le gp (fun r hr => by
      dsimp only [gap]; linarith only [floor r hr,bound sm hr]) (by simpa only [sub_eq_add_neg,add_comm (-k)] using int)
    change 0≤y i 0+(-k)+ε i*(∫ r in Ioi (0:ℝ), r/(-k+W i r)) ∧ _ at h
    have massEq : (∫ r in Ioi (0:ℝ), r/(-k+W i r))=J i := by simp only [J,radialMass,sub_eq_add_neg,add_comm (-k)]
    rw [massEq] at h
    rw [le_div_iff₀ ep,div_le_iff₀ ep]
    rw [show (J i-ε i*(J i)^2/gap)*ε i=ε i*J i-ε i^2*(J i)^2/gap by ring]
    constructor <;> linarith only [h.1,h.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using jc.sub err) jc (est.mono fun _ h => h.1) (est.mono fun _ h => h.2)

end SparseLienard
