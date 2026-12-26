module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestReferences
public import ClassicalLienard.CrestStrip

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology ContDiff

theorem reference_continuous {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ContinuousOn (referenceHeight P m j b R H σ) (Icc (-M) M ×ˢ Icc (-M) M) := by
  filter_upwards [chart_marks degree two jm even zero focus b M 0 hp D,eventually_gt_atTop (0:ℝ)] with R marks rp
  let F := fun w : ℝ×ℝ => -(chart P m j b R⁻¹ w)
  let ε := (R/R^m)^2
  have smooth : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×Plane => fieldValue (field (F z.1) ε) z.2) := by
    apply contDiff_pi.mpr; intro i; fin_cases i
    · change ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×Plane => fieldValue (field (F z.1) ε) z.2 0)
      simp only [field_x,F,eval_neg,chart_eval,crest,dilatedRemainder]; fun_prop
    · change ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×Plane => fieldValue (field (F z.1) ε) z.2 1)
      simp only [field_y]; fun_prop
  intro w hw
  obtain ⟨_,_,S,_,_,_,_⟩ := marks w hw σ side 0 (by simp)
  obtain ⟨G,_⟩ := S.refFlight.exists_flip
  simp only [neg_neg] at G
  have sn : σ≠0 := by rcases side with rfl|rfl <;> norm_num
  have axis := (chart_focus degree jm zero focus rp b w).1
  exact (continuous_lowerHit_parameter (fun w => field (F w) ε) smooth G sn
    (by simp [F,axis,hp.ne']) (by simp [F,axis,S.refFlight.upper_pos.ne'])).neg.continuousWithinAt

/-- For each fixed horizontal calibration, the vertical calibration can
be chosen in the interior so that the two actual upper-axis references
coincide. Both lower hits equal the same prescribed physical ordinate. -/
theorem matched_reference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (jo : Odd j) (jp : 1<j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    {M d H : ℝ} (dp : 0<d) (dM : d≤M) (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ lam∈Icc (-M) M, ∃ θ∈Ioo (-d) d, ∃ k>0,
      referenceHeight P m j (P.coeff j) R H 1 (lam,θ)=k ∧ referenceHeight P m j (P.coeff j) R H (-1) (lam,θ)=k ∧
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        Nonempty (HalfFlight (field (exterior P m j P.leadingCoeff (P.coeff j) R lam θ) 1) σ (R^m*k) (-(R^m*H))) := by
  let b := P.coeff j
  filter_upwards [reference_difference degree two jm even jo jp cp nz high zero focus M hp D dp,
    reference_continuous degree two jm even zero focus b M 1 (.inl rfl) hp D,
    reference_continuous degree two jm even zero focus b M (-1) (.inr rfl) hp D,
    chart_marks degree two jm even zero focus b M 0 hp D,eventually_gt_atTop (0:ℝ)] with R residual plus minus marks rp
  intro lam loc
  let height := fun σ => referenceHeight P m j b R H σ
  let f := fun θ => height 1 (lam,θ)-height (-1) (lam,θ)
  have incl : Icc (-d) d⊆Icc (-M) M := Icc_subset_Icc (neg_le_neg dM) dM
  have cont : ContinuousOn f (Icc (-d) d) :=
    (plus.sub minus).comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨loc,incl hθ⟩)
  have dd := (neg_lt_self dp).le
  have sides (θ : ℝ) (ht : θ∈Icc (-d) d) : |R^(m-j)*f θ-2*θ|<d := residual (lam,θ) ⟨loc,incl ht⟩
  have low : f (-d)<0 := by
    apply neg_of_mul_neg_right _ (pow_pos rp (m-j)).le
    linarith only [(abs_lt.mp (sides (-d) (left_mem_Icc.mpr dd))).2,dp]
  have up : 0<f d := by
    apply pos_of_mul_pos_right _ (pow_pos rp (m-j)).le
    linarith only [(abs_lt.mp (sides d (right_mem_Icc.mpr dd))).1,dp]
  obtain ⟨θ,interior,closed⟩ := intermediate_value_Ioo dd cont (show (0:ℝ)∈Ioo (f (-d)) (f d) from ⟨low,up⟩)
  let w := (lam,θ)
  have inside : w∈Icc (-M) M ×ˢ Icc (-M) M := ⟨loc,incl (Ioo_subset_Icc_self interior)⟩
  have eq : height 1 w=height (-1) w := sub_eq_zero.mp closed
  let k := height 1 w
  let F := chart P m j b R⁻¹ w
  let ε := (R/R^m)^2
  have shots (σ : ℝ) (side : σ=1 ∨ σ= -1) : Nonempty (HalfFlight (field F ε) σ k (-H)) := by
    obtain ⟨_,_,S,_,_,_,_⟩ := marks w inside σ side 0 (by simp)
    have equal : S.reference=k := S.reference_eq.trans (show height σ w=k by rcases side with rfl|rfl; rfl; exact eq.symm)
    exact ⟨equal ▸ S.refFlight⟩
  refine ⟨θ,interior,k,(shots 1 (.inl rfl)).some.upper_pos,rfl,eq.symm,?_⟩
  intro σ side
  have scale := (shots σ side).some.rescale rp (pow_pos rp m)
  have literal : rescaled F R (R^m)=exterior P m j P.leadingCoeff b R lam θ := by
    apply Polynomial.funext; intro x
    rw [eval_rescaled,chart_scale degree jm rp,show R*(x/R)=x by field_simp]
  simpa only [literal,show ε*(R^m/R)^2=1 by dsimp [ε]; field_simp,mul_neg] using
    (show Nonempty (HalfFlight _ _ _ _) from ⟨scale⟩)

end ClassicalLienard.Cap
