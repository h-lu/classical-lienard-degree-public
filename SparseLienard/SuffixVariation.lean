module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RunningMinimum
public import SparseLienard.SymmetricVariation

public section

/-! First variation of an actual running minimum. Perturbed minimizers
may move or split. Uniqueness is used only for the unperturbed minimizer
at the particular radius being differentiated. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

theorem suffixMin_sub_le {f g : ℝ → ℝ} {a b D : ℝ} (ab : a ≤ b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (close : ∀ r ∈ Icc a b, |f r-g r| ≤ D) :
    |suffixMin f b a-suffixMin g b a| ≤ D := by
  obtain ⟨u,hu,fu,minF⟩ := suffixMin_attained ab fc
  obtain ⟨v,hv,gv,minG⟩ := suffixMin_attained ab gc
  rw [← fu,← gv,abs_le]
  exact ⟨by linarith only [minG u hu,(abs_le.mp (close u hu)).1],
    by linarith only [minF v hv,(abs_le.mp (close v hv)).2]⟩

private theorem compact_argmin_limit {ι : Type*} {L : Filter ι} {K : Set ℝ} (compact : IsCompact K)
    {f : ℝ → ℝ} (fc : Continuous f) {u : ι → ℝ} {v : ℝ}
    (inside : ∀ i, u i∈K) (unique : ∀ x∈K, f x=f v → x=v)
    (limit : Tendsto (fun i => f (u i)) L (𝓝 (f v))) : Tendsto u L (𝓝 v) := by
  apply compact.tendsto_nhds_of_unique_mapClusterPt (.of_forall inside)
  intro x hx cluster
  apply unique x hx
  exact eq_of_nhds_neBot ((cluster.continuousAt_comp fc.continuousAt).clusterPt.mono limit)

/-- Differentiating the *value* of the minimum: its radial argument
need not have a derivative. The secondary perturbation has zero jet. -/
theorem suffixMin_variation {f q r : ℝ → ℝ} (fc : Continuous f) (qc : Continuous q) (rc : Continuous r)
    {a b v : ℝ} (hv : v∈Icc a b) (least : ∀ x∈Icc a b, f v ≤ f x)
    (unique : ∀ x∈Icc a b, f x=f v → x=v) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => suffixMin (fun x => f x+t*q x+s t*r x) b a) (q v) 0 := by
  let K := Icc a b
  let p := fun t x => f x+t*q x+s t*r x
  let m := fun t => suffixMin (p t) b a
  have minim (t : ℝ) := suffixMin_attained (hv.1.trans hv.2)
    ((fc.add (qc.const_mul t)).add (rc.const_mul (s t))).continuousOn
  choose u mem val opt using minim
  have mu (t : ℝ) : p t (u t)=m t := val t
  have p0 (x : ℝ) : p 0 x=f x := by simp [p,sz]
  have base : m 0=f v := by
    have top := opt 0 v hv
    change p 0 _ ≤ p 0 _ at top
    rw [p0,p0] at top
    rw [← mu,p0]
    exact le_antisymm top (least _ (mem 0))
  obtain ⟨M,bq⟩ := isCompact_Icc.exists_bound_of_continuousOn (qc.continuousOn : ContinuousOn q K)
  obtain ⟨N,br⟩ := isCompact_Icc.exists_bound_of_continuousOn (rc.continuousOn : ContinuousOn r K)
  let e := fun t : ℝ => |t| *M+|s t| *N
  have perturb (t x : ℝ) (hx : x∈K) : |p t x-f x| ≤ e t := by
    rw [show p t x-f x=t*q x+s t*r x by dsimp [p]; ring]
    apply (abs_add_le ..).trans
    simp only [abs_mul,e]
    exact add_le_add (mul_le_mul_of_nonneg_left (bq x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (br x hx) (abs_nonneg _))
  have sLim : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [sz] using sd.continuousAt.tendsto
  have eLim : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa [e] using (((continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const M).add (sLim.abs.mul_const N))
  have uLim : Tendsto u (𝓝 0) (𝓝 v) := by
    apply compact_argmin_limit isCompact_Icc fc mem unique
    have up : Tendsto (fun t => f v+2*e t) (𝓝 0) (𝓝 (f v)) := by simpa using (eLim.const_mul 2).const_add (f v)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun t => least _ (mem t)) ?_
    intro t
    have top : p t (u t) ≤ p t v := opt t v hv
    linarith only [top,(abs_le.mp (perturb t (u t) (mem t))).1,(abs_le.mp (perturb t v hv)).2]
  let L := 𝓝[≠] (0:ℝ)
  have ratio : Tendsto (fun t : ℝ => t⁻¹*s t) L (𝓝 0) := by
    simpa [smul_eq_mul,sz,L] using (hasDerivAt_iff_tendsto_slope_zero.mp sd)
  let D := fun t x => q x+(t⁻¹*s t)*r x
  have limV : Tendsto (fun t => D t v) L (𝓝 (q v)) := by
    simpa [D] using (ratio.mul_const (r v)).const_add (q v)
  have limU : Tendsto (fun t => D t (u t)) L (𝓝 (q v)) := by
    have U := uLim.mono_left (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [D] using (qc.continuousAt.tendsto.comp U).add (ratio.mul (rc.continuousAt.tendsto.comp U))
  have bounds : ∀ᶠ t in L, min (D t (u t)) (D t v) ≤ t⁻¹*(m t-m 0) ∧
      t⁻¹*(m t-m 0) ≤ max (D t (u t)) (D t v) := by
    filter_upwards [show ∀ᶠ t in L, t≠0 from self_mem_nhdsWithin] with t ne
    have ranges : t*q (u t)+s t*r (u t) ≤ m t-m 0 ∧ m t-m 0 ≤ t*q v+s t*r v := by
      have top : p t (u t) ≤ p t v := opt t v hv
      rw [base,← mu]; dsimp only [p] at top ⊢
      exact ⟨by linarith only [least _ (mem t)],by linarith only [top]⟩
    have eq (x) : t⁻¹*(t*q x+s t*r x)=D t x := by dsimp only [D]; field_simp
    rcases lt_or_gt_of_ne ne with neg|pos
    · have hi := mul_le_mul_of_nonpos_left ranges.1 (inv_nonpos.mpr neg.le)
      have lo := mul_le_mul_of_nonpos_left ranges.2 (inv_nonpos.mpr neg.le)
      rw [eq] at hi lo
      exact ⟨(min_le_right ..).trans lo,hi.trans (le_max_left ..)⟩
    · have lo := mul_le_mul_of_nonneg_left ranges.1 (inv_nonneg.mpr pos.le)
      have hi := mul_le_mul_of_nonneg_left ranges.2 (inv_nonneg.mpr pos.le)
      rw [eq] at lo hi
      exact ⟨(min_le_left ..).trans lo,hi.trans (le_max_right ..)⟩
  have limit := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using limU.min limV) (by simpa only [max_self] using limU.max limV)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa only [zero_add,smul_eq_mul] using limit)

end SparseLienard
