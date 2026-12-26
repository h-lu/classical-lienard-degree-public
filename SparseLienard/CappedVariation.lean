module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SuffixVariation
public import SparseLienard.PolynomialRateBounds

@[expose] public section

/-! Differentiation of the actual capped Stieltjes action on a fixed
cut. The radial first variation of the cap may jump at landing radii
and at cap crossings. Only almost-everywhere interior values enter. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology Interval

def profileCap (E Q R : ℝ[X]) (z : ℝ × ℝ) (h A x : ℝ) :=
  min h (suffixMin (perturbedProfile E Q R z) A x)

theorem profileCap_continuous (E Q R : ℝ[X]) (z : ℝ × ℝ) (h A : ℝ) :
    ContinuousOn (profileCap E Q R z h A) (Icc 0 A) := by
  have pc : ContDiff ℝ 1 (perturbedProfile E Q R z) := by
    have eq : (perturbedPolynomial E Q R z).eval=perturbedProfile E Q R z := funext (perturbedPolynomial_eval E Q R z)
    rw [← eq]; simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (perturbedPolynomial E Q R z) 1
  obtain ⟨k,lip⟩ := pc.contDiffOn.exists_lipschitzOnWith (s := Icc 0 A) one_ne_zero (convex_Icc ..) isCompact_Icc
  exact continuousOn_const.inf (suffixMin_lipschitz lip).continuousOn

theorem profileCap_zero (E Q R : ℝ[X]) (h A x : ℝ) :
    profileCap E Q R 0 h A x=min h (suffixMin E.eval A x) := by
  have eq : perturbedProfile E Q R 0=E.eval := by funext r; simp [perturbedProfile]
  rw [profileCap,eq]

theorem hasDerivAt_profileCap {E Q R : ℝ[X]} {a A v h : ℝ} (hv : v∈Icc a A)
    (least : ∀ x∈Icc a A, E.eval v ≤ E.eval x) (unique : ∀ x∈Icc a A, E.eval x=E.eval v → x=v)
    (regular : E.eval v≠h) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => profileCap E Q R (t,s t) h A a) (if E.eval v<h then Q.eval v else 0) 0 := by
  let m := fun t => suffixMin (perturbedProfile E Q R (t,s t)) A a
  have d : HasDerivAt m (Q.eval v) 0 := suffixMin_variation E.continuous Q.continuous R.continuous hv least unique sd sz
  have base : m 0=E.eval v := by
    obtain ⟨u,hu,eq,minimal⟩ := suffixMin_attained (hv.1.trans hv.2) E.continuous.continuousOn
    have eq0 : perturbedProfile E Q R (0,s 0)=E.eval := by funext r; simp [perturbedProfile,sz]
    dsimp only [m]; rw [eq0]
    exact eq.symm.trans (le_antisymm (minimal _ hv) (least _ hu))
  rcases lt_or_gt_of_ne regular with low|high
  · rw [ite_eq_left low]; apply d.congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually_lt continuousAt_const (base.trans_lt low)] with t ht
    exact min_eq_right ht.le
  · rw [ite_eq_right high.not_gt]; apply (hasDerivAt_const (0:ℝ) h).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt d.continuousAt (high.trans_eq base.symm)] with t ht
    exact min_eq_left ht.le

/-- The profile cap is Lipschitz in the two coefficients, including at
multiple minimizing radii and at the terminal height. -/
theorem profileCap_sub_bound (E Q R : ℝ[X]) (h A : ℝ) :
    ∃ M : ℝ, ∀ z y : ℝ × ℝ, ∀ x∈Icc 0 A,
      |profileCap E Q R z h A x-profileCap E Q R y h A x| ≤
        (|z.1-y.1|+|z.2-y.2|)*M := by
  obtain ⟨M,bq⟩ := isCompact_Icc.exists_bound_of_continuousOn (Q.continuous.continuousOn : ContinuousOn Q.eval (Icc 0 A))
  obtain ⟨N,br⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.continuous.continuousOn : ContinuousOn R.eval (Icc 0 A))
  refine ⟨max M N,fun z y x hx => ?_⟩
  have pc (z : ℝ × ℝ) : Continuous (perturbedProfile E Q R z) := (E.continuous.add (Q.continuous.const_mul _)).add (R.continuous.const_mul _)
  have cap (v w : ℝ) : |min h v-min h w| ≤ |v-w| := by simpa using abs_min_sub_min_le_max h v h w
  apply (cap _ _).trans
  apply suffixMin_sub_le hx.2 (pc _).continuousOn (pc _).continuousOn
  intro u hu
  have mem : u∈Icc 0 A := ⟨hx.1.trans hu.1,hu.2⟩
  rw [show perturbedProfile E Q R z u-perturbedProfile E Q R y u=
    (z.1-y.1)*Q.eval u+(z.2-y.2)*R.eval u by dsimp [perturbedProfile]; ring,add_mul]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((bq u mem).trans (le_max_left ..)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((br u mem).trans (le_max_right ..)) (abs_nonneg _))

/-- The derivative of a fixed-weight Stieltjes action. Uniform control of
the difference quotients follows from coefficient bounds, independently
of how the minimizers move. -/
theorem profileCap_weight_variation_to {E Q R : ℝ[X]} (g : ℝ[X]) {h A : ℝ} (ap : 0 ≤ A) {cut : ℝ} (inside : A ≤ cut)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) {χ : ℝ → ℝ}
    (atA : HasDerivAt (fun t => profileCap E Q R (t,s t) h cut A) (χ A) 0)
    (atZ : HasDerivAt (fun t => profileCap E Q R (t,s t) h cut 0) (χ 0) 0)
    (der : ∀ᵐ x ∂volume.restrict (Ioc 0 A), HasDerivAt (fun t => profileCap E Q R (t,s t) h cut x) (χ x) 0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h cut) g A)
      (inwardWeightedAction χ g A) 0 := by
  let f := fun t x => profileCap E Q R (t,s t) h cut x*g.derivative.eval x
  let D := fun t x => t⁻¹*(f t x-f 0 x)
  let L := 𝓝[≠] (0:ℝ)
  have ratio : Tendsto (fun t : ℝ => t⁻¹*s t) L (𝓝 0) := by
    simpa [smul_eq_mul,sz,L] using (hasDerivAt_iff_tendsto_slope_zero.mp sd)
  obtain ⟨M,bound⟩ := profileCap_sub_bound E Q R h cut
  have fc (t : ℝ) : ContinuousOn (f t) (Icc 0 A) :=
    ((profileCap_continuous E Q R _ h cut).mono (Icc_subset_Icc_right inside)).mul g.derivative.continuous.continuousOn
  have μ : Ι (0:ℝ) A=Ioc 0 A := uIoc_of_le ap
  have lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := L)
    (a := 0) (b := A) (F := D) (f := fun x => χ x*g.derivative.eval x)
    (fun x => 2*M*|g.derivative.eval x|)
  have intLim : Tendsto (fun t => ∫ x in (0:ℝ)..A, D t x) L (𝓝 (∫ x in (0:ℝ)..A, χ x*g.derivative.eval x)) := by
    apply lim
    · apply Eventually.of_forall; intro t
      rw [μ]
      exact (((fc t).sub (fc 0)).const_mul t⁻¹).aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
    · filter_upwards [ratio.abs.eventually_lt_const (show |(0:ℝ)|<1 by norm_num),show ∀ᶠ t in L, t≠0 from self_mem_nhdsWithin] with t small ne
      apply Eventually.of_forall; intro x hx
      have mem : x∈Icc 0 A := Ioc_subset_Icc_self (μ ▸ hx)
      have dif := bound (t,s t) (0,s 0) x ⟨mem.1,mem.2.trans inside⟩
      simp only [sz,sub_zero] at dif
      have norm : |t⁻¹| *(|t|+|s t|) ≤ 2 := by
        rw [mul_add,abs_inv,inv_mul_cancel₀ (abs_pos.mpr ne).ne',← abs_inv,← abs_mul]
        linarith only [small]
      have mn : 0 ≤ M := by
        have tmp := bound (1,0) (0,0) x ⟨mem.1,mem.2.trans inside⟩
        simpa using (abs_nonneg _).trans tmp
      dsimp only [D,f]; rw [sz,Real.norm_eq_abs,← sub_mul,abs_mul,abs_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ |t⁻¹| *((|t|+|s t|)*M) := mul_le_mul_of_nonneg_left dif (abs_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right norm mn
    · exact (continuous_const.mul g.derivative.continuous.abs).intervalIntegrable _ _
    · rw [μ,← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [der] with x d
      simpa only [zero_add,smul_eq_mul,D,f] using (hasDerivAt_iff_tendsto_slope_zero.mp (d.mul_const (g.derivative.eval x)))
  have di : HasDerivAt (fun t => ∫ x in (0:ℝ)..A, f t x) (∫ x in (0:ℝ)..A, χ x*g.derivative.eval x) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [zero_add,smul_eq_mul,D,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((fc _).intervalIntegrable_of_Icc ap) ((fc _).intervalIntegrable_of_Icc ap)] using intLim
  exact ((atA.mul_const (g.eval A)).sub (atZ.mul_const (g.eval 0))).sub di

/-- The integral and the suffix cutoff have the same endpoint. -/
theorem profileCap_weight_variation {E Q R : ℝ[X]} (g : ℝ[X]) {h A : ℝ} (ap : 0 ≤ A)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) {χ : ℝ → ℝ}
    (atA : HasDerivAt (fun t => profileCap E Q R (t,s t) h A A) (χ A) 0)
    (atZ : HasDerivAt (fun t => profileCap E Q R (t,s t) h A 0) (χ 0) 0)
    (der : ∀ᵐ x ∂volume.restrict (Ioc 0 A), HasDerivAt (fun t => profileCap E Q R (t,s t) h A x) (χ x) 0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A) g A)
      (inwardWeightedAction χ g A) 0 :=
  profileCap_weight_variation_to g ap le_rfl sd sz atA atZ der

end SparseLienard
