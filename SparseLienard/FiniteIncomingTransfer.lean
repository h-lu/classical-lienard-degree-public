module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ProfileComparison

public section

/-! Identification of the lower axis hit by moving a common finite cut
out along a prescribed-height incoming graph. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

/-- Profiles are compared only on fixed compact radii. The finite inward
legs may end at different turns and need only satisfy the two-scale cut
bound, with the cut chosen before the finite parameter. -/
theorem finite_hits_tendsto_incoming {ι : Type*} {f : Filter ι} {q : ℝ → ℝ} {p : ι → ℝ → ℝ}
    {ε a : ℝ} {Y : ℝ → ℝ} (G : IncomingGraph q ε a Y) (en : 0≤ε)
    {h lower : ι → ℝ} (height : Tendsto h f (𝓝 a)) {e : ℝ → ℝ} (tail : Tendsto e atTop (𝓝 0))
    (profiles : ∀ K≥(0:ℝ), TendstoUniformlyOn p q f (Icc 0 K))
    (cuts : ∀ᶠ K : ℝ in atTop, ∀ η>0, ∀ᶠ i in f, ∃ y : ℝ → ℝ,
      InwardGraphOn (p i) ε (Icc 0 K) y ∧ y 0=lower i ∧ 0≤h i-y K ∧ h i-y K≤η+e K) :
    Tendsto lower f (𝓝 (Y 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ dp
  let η := δ/5
  have ep : 0<η := div_pos dp (by norm_num)
  obtain ⟨K,kp,small,close,legs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tail.eventually_lt_const ep).and ((Metric.tendsto_nhds.mp G.atInfinity η ep).and cuts))).exists
  have nearby := Metric.tendstoUniformlyOn_iff.mp (profiles K kp) η ep
  filter_upwards [legs η ep,nearby,Metric.tendsto_nhds.mp height η ep] with i leg same near
  obtain ⟨y,F,hit,nn,loss⟩ := leg
  rw [Real.dist_eq] at near close ⊢
  have bound {x} (hx : x∈Icc 0 K) : |p i x-q x|≤4*η := by
    have val := same x hx
    rw [Real.dist_eq,abs_sub_comm] at val
    linarith only [val,ep]
  have last : |y K-Y K|≤4*η := by
    apply abs_le.mpr
    constructor <;> linarith only [small,nn,loss,(abs_lt.mp near).1,(abs_lt.mp near).2,
      (abs_lt.mp close).1,(abs_lt.mp close).2]
  have eq := F.profile_error (G.graph.mono Icc_subset_Ici_self) en (fun _ hx => bound hx) last 0 (left_mem_Icc.mpr kp)
  rw [hit] at eq
  exact eq.trans_lt (by dsimp only [η]; linarith only [dp])

end SparseLienard
