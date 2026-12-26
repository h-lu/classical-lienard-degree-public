module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RisingFlightAction
public import SparseLienard.RisingProfileDrop
public import SparseLienard.R48FoldAction

public section

/-! Uniform first-order tracking for physical turns on the rising part
of the normalized terminal profile, through its possibly flat origin. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnRadius normalized foldEpsilon sideAction
set_option maxHeartbeats 850000

theorem rising_flight_tracking {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M σ : ℝ) (side : σ=1 ∨ σ= -1) {η : ℝ} (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let Q := radial P d m σ R⁻¹ w
      ∀ {h b : ℝ} (S : HalfFlight (field F ε) σ h b),
        let z := turnRadius F ε σ h
        z≤1 → |(h-Q.eval z)*R|<η ∧ |(ε*sideAction S-slopeIntegral Q.derivative.divX Q.derivative.divX 0 z)*R|<η := by
  let K := controlBox lo hi M
  obtain ⟨L,bnd⟩ := (smooth_radial P d m σ).derivPoly.divXPoly.compact_variation
    (isCompact_Icc.prod (compact_controlBox lo hi M) : IsCompact (Icc (-(1:ℝ)) 1 ×ˢ K)) zero_le_one
  let B : ℝ := L+1
  have one : 1≤B := by dsimp [B]; linarith only [L.2]
  have largeL : (L:ℝ)≤B := by dsimp [B]; linarith
  have bp := zero_lt_one.trans_le one
  let τ := η/(8*B)
  have tp : 0<τ := div_pos tol (by positivity)
  have iden : τ*(8*B)=η := div_mul_cancel₀ _ (mul_pos (by norm_num) bp).ne'
  have cheap : 2*τ<η := by nlinarith only [iden,tp,mul_le_mul_of_nonneg_left one tp.le]
  have rise : StrictMonoOn (crestPoly d P.leadingCoeff).eval (Icc 0 1) := by
    simpa only [crestPoly_eval] using crest_rises (by omega : 1≤d) cp
  have drops := uniform_rising_drop (compact_controlBox lo hi M) (smooth_jetPoly P d m σ) rise tendsto_inv_atTop_zero
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => inv_pos.mpr h) tp
  have slow : Tendsto (fun R : ℝ => 1/R^(d-2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [drops,slow.eventually_lt_const tp,eventually_gt_atTop (1:ℝ)] with R drop small big
  have rp := zero_lt_one.trans big
  have ep : 0<foldEpsilon d R := by unfold foldEpsilon; positivity
  have time : Real.sqrt (foldEpsilon d R)*R=1/R^(d-2) := by
    rw [sqrt_foldEpsilon (by omega) rp,show R^(d-1)=R^(d-2)*R by rw [← pow_succ]; congr 1; omega]
    field_simp
  have upper : (Real.sqrt (foldEpsilon d R)*1+τ*R⁻¹)*R<2*τ := by
    rw [add_mul,mul_one,time,mul_assoc,inv_mul_cancel₀ rp.ne',mul_one]; linarith only [small]
  intro w hw
  dsimp only
  intro h b S cut
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have coord (x : ℝ) : (radial P d m σ R⁻¹ w).eval x=(normalized P d m R w).eval (σ*x) := by
    simp only [radial_eq deg md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have ti : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big.le⟩
  have rate := S.rising_turn_action ep unit ((double_zero_iff _).mp (normalized_double_zero dvd (by omega : 2≤d) mm R w)).1
    coord (radial_slope dvd deg md mm ed rp w σ side) (radial_slope_factor dvd deg md mm ed rp w σ side) cut
    (drop w hw) (fun x hx => ((bnd (R⁻¹,w) ⟨ti,hw⟩ x hx).2).trans largeL)
  rw [abs_mul,abs_of_pos rp,abs_mul,abs_of_pos rp]
  refine ⟨(mul_le_mul_of_nonneg_right rate.1 rp.le).trans_lt (upper.trans cheap),?_⟩
  have first := mul_le_mul_of_nonneg_right rate.2 rp.le
  have second := mul_lt_mul_of_pos_right upper bp
  linarith only [first,second,iden,tol]

end SparseLienard.R48Fold
