module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldGap

public section

/-! The finite logarithmic error is negligible after division by the
inverse-scale perturbation, for every fixed cut and slope bound. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter
open scoped Topology

private theorem eps_log_bound {ε : ℝ} (ep : 0<ε) (small : ε≤1) :
    ε*|Real.log ε|≤2*Real.sqrt ε := by
  let a := Real.sqrt ε
  have ap : 0<a := Real.sqrt_pos.mpr ep
  have sqr : a^2=ε := Real.sq_sqrt ep.le
  have bnd := Real.log_le_sub_one_of_pos (inv_pos.mpr ap)
  rw [Real.log_inv] at bnd
  have h := mul_le_mul_of_nonneg_left bnd (sq_nonneg a)
  rw [abs_of_nonpos (Real.log_nonpos ep.le small),← sqr,Real.log_pow]
  have id : a^2*(a⁻¹-1)=a-a^2 := by field_simp
  rw [id] at h
  rw [Real.sqrt_sq ap.le]
  change a^2 * -((2:ℝ)*Real.log a)≤2*a
  linarith only [h,sq_nonneg a]

theorem gapError_small {d : ℕ} (hd : 3≤d) (C L : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, gapError (foldEpsilon d R) C L*R<η := by
  let M := C*L+2*L^2+Real.log (max 1 (C^2/2))+4
  have speed : Tendsto (fun R : ℝ => M/R^(d-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [eventually_gt_atTop (1:ℝ),speed.eventually_lt_const ep] with R high fast
  let ε := foldEpsilon d R
  let a := Real.sqrt ε
  have rp := zero_lt_one.trans high
  have epos : 0<ε := sq_pos_of_pos (div_pos rp (pow_pos rp d))
  have eq : a=1/R^(d-1) := sqrt_foldEpsilon (by omega) rp
  have small : a≤1 := by rw [eq]; exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ high.le) |>.trans_eq (by norm_num)
  have ap : 0<a := Real.sqrt_pos.mpr epos
  have sqr : a^2=ε := Real.sq_sqrt epos.le
  have en : ε≤a := by rw [← sqr,sq]; exact mul_le_of_le_one_right ap.le small
  have lg := eps_log_bound epos (en.trans small)
  have logp := Real.log_nonneg (le_max_left (1:ℝ) (C^2/2))
  have cmp : gapError ε C L≤M*a := by
    dsimp only [gapError,M]
    change a*C*L+2*L^2*ε+ε*(|Real.log ε|+_)+ε*|Real.log ε|≤_
    linarith only [lg,mul_le_mul_of_nonneg_left en (by positivity : 0≤2*L^2),mul_le_mul_of_nonneg_right en logp]
  have powd : R^(d-1)=R^(d-2)*R := by rw [← pow_succ]; congr 1; omega
  have id : M*a*R=M/R^(d-2) := by rw [eq,powd]; field_simp
  exact ((mul_le_mul_of_nonneg_right cmp rp.le).trans_eq id).trans_lt fast

end SparseLienard.R48Fold
