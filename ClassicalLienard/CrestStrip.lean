module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestMarks

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- With a barrier in the reflected field, all intermediate upper heights
really return. We vary the lower axis ordinate and reverse the obtained
half-flight, including when the original linear term is nonzero. -/
theorem return_strip {P : ℝ[X]} {ε σ h k b d X : ℝ}
    (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2*Real.sqrt ε)
    (ep : 0<ε) (unit : σ*σ=1) (xp : 0<X) (barrier : P.eval (σ*X)<d)
    (F : HalfFlight (field P ε) σ h b) (G : HalfFlight (field P ε) σ k d) (hk : h≤k) :
    ∀ y∈Icc h k, ∃ v, Nonempty (HalfFlight (field P ε) σ y v) := by
  rcases hk.eq_or_lt with eq|lt
  · intro y hy
    have equal := le_antisymm (hy.2.trans eq.ge) hy.1
    subst y
    exact ⟨b,⟨F⟩⟩
  have order := neg_lt_neg (strict_hit_of_launch ep unit F G lt)
  have nz : (-P).eval 0=0 := by simp [zero]
  have nf : |(-P).derivative.eval 0|<2*Real.sqrt ε := by simpa using focus
  let K := fun x => -lowerHit (field (-P) ε) σ x
  have existsLeg (x : ℝ) (hx : x∈Icc (-b) (-d)) :
      Nonempty (HalfFlight (field (-P) ε) σ x (lowerHit (field (-P) ε) σ x)) := by
    obtain ⟨u,⟨A⟩⟩ := halfFlight_of_focus_barrier nz nf ep unit ((neg_pos.mpr F.lower_neg).trans_le hx.1) xp
      (hx.2.trans_lt (by simpa only [eval_neg] using neg_lt_neg barrier))
    rw [lowerHit_eq A]; exact ⟨A⟩
  have cont : ContinuousOn K (Icc (-b) (-d)) := by
    intro x hx
    have sn : σ≠0 := by rintro rfl; norm_num at unit
    exact (actual_half_germ nz sn (existsLeg x hx).some).choose_spec.2.2.1.continuousAt.neg.continuousWithinAt
  have ends {u v : ℝ} (A : HalfFlight (field P ε) σ u v) : K (-v)=u := by
    obtain ⟨A',_⟩ := A.exists_flip
    simp only [K,lowerHit_eq A',neg_neg]
  intro y hy
  obtain ⟨x,hx,atY⟩ := intermediate_value_Icc order.le cont (by simpa only [ends F,ends G] using hy : y∈Icc (K (-b)) (K (-d)))
  obtain ⟨L,_⟩ := (existsLeg x hx).some.exists_flip
  exact ⟨-x,by simpa only [neg_neg,← atY,K] using (show Nonempty (HalfFlight _ _ _ _) from ⟨L⟩)⟩

/-- In a finite physical exterior field, the whole interval up to the
reference returns on the specified side, for every physical target.
The same radius works on the two sides and throughout the control box. -/
theorem Cap.physical_return_strip {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (Cap.crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ h : ℝ, |h|≤A →
      let F := exterior P m j P.leadingCoeff b R w.1 w.2
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F 1 σ (R^m*H) (R*z), S.flight.path S.time 1=h ∧
        ∀ y∈Icc S.upper S.reference, ∃ v, Nonempty (HalfFlight (field F 1) σ y v) := by
  have margin := sub_pos.mpr D.barrier
  filter_upwards [Cap.physical_marks degree two jm even zero focus b M A hp D,
    Cap.chart_uniform degree jm even b M D.cut margin,eventually_gt_atTop (0:ℝ)] with R marks close rp
  intro w hw σ side h hh
  obtain ⟨z,hz,S,hit⟩ := marks w hw σ side h hh
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have dc := (((zero_lt_one.trans D.beyond).trans D.interval).trans D.separated).trans D.finite
  have near := (abs_lt.mp (close w hw σ side D.cut (right_mem_Icc.mpr dc.le))).2
  have low : (Cap.chart P m j b R⁻¹ w).eval (σ*D.cut)< -H := by linarith only [near]
  have val := Cap.chart_scale degree jm rp b (σ*D.cut) w
  have wall : (exterior P m j P.leadingCoeff b R w.1 w.2).eval (σ*(R*D.cut))< -(R^m*H) := by
    rw [mul_left_comm σ R D.cut,← val,← mul_neg]
    exact mul_lt_mul_of_pos_left low (pow_pos rp m)
  have f : |(exterior P m j P.leadingCoeff b R w.1 w.2).derivative.eval 0|<2*Real.sqrt 1 := by
    simpa [← coeff_zero_eq_eval_zero,coeff_derivative,exterior] using focus
  exact ⟨z,hz,S,hit,return_strip (by simpa using zero) f zero_lt_one unit (mul_pos rp dc) wall S.flight S.refFlight S.upper_lt.le⟩

end ClassicalLienard
