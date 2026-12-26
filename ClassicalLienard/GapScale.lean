module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MarkedAbsolute
public import SparseLienard.R48FoldRate
import all SparseLienard.R48FoldRate

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter SparseLienard
open scoped Topology
open private eps_log_bound from SparseLienard.R48FoldRate

/-- A square-root error for the unscaled logarithmic deficit persists
when the two upper ordinates and the linear divergence vary with the field. -/
theorem ordinary_gap_error {ε u v I low top C M δ Z d c : ℝ}
    (ep : 0<ε) (small : ε≤1) (up : 0<u) (uv : u<v) (lp : 0<low) (base : low≤v) (high : v≤top)
    (cp : 0≤C) (mp : 0≤M) (dp : 0<d) (delta : 0<δ) (zp : 0≤Z) (slope : |c|≤2*Real.sqrt ε)
    (estimate : |-ε*Real.log ((v^2-u^2)/(2*ε))-I| ≤
      Real.sqrt ε*C*M+|c| *((Z/d+d*(ε/δ))+C*M)+M^2*ε+
        ε*(|Real.log ε|+Real.log (max 1 (C^2/2)))) :
    |-ε*Real.log (v-u)-I| ≤
      (C*M+2*(Z/d+d/δ+C*M)+M^2+4+Real.log (max 1 (C^2/2))+
        (|Real.log (low/2)|+|Real.log top|))*Real.sqrt ε := by
  let a := Real.sqrt ε
  let mean := (v+u)/2
  have ap : 0<a := Real.sqrt_pos.mpr ep
  have a1 : a≤1 := Real.sqrt_le_one.mpr small
  have ea : ε≤a := by
    have sq := Real.sq_sqrt ep.le
    change a^2=ε at sq
    calc ε = a*a := by rw [← pow_two,sq]
         _ ≤ a := mul_le_of_le_one_right ap.le a1
  have lowM : low/2 ≤ mean := by dsimp [mean]; linarith only [base,up]
  have highM : mean≤top := by dsimp [mean]; linarith only [uv,high]
  have mn := (half_pos lp).trans_le lowM
  let K := |Real.log (low/2)|+|Real.log top|
  have kn : 0≤K := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have logs : |Real.log mean|≤K := by
    apply abs_le.mpr
    have l := Real.log_le_log (half_pos lp) lowM
    have r := Real.log_le_log mn highM
    dsimp only [K]; constructor <;> linarith only [l,r,neg_abs_le (Real.log (low/2)),le_abs_self (Real.log top),abs_nonneg (Real.log (low/2)),abs_nonneg (Real.log top)]
  have exactLog : Real.log ((v^2-u^2)/(2*ε))=Real.log (v-u)+Real.log mean-Real.log ε := by
    rw [show (v^2-u^2)/(2*ε)=(v-u)*mean/ε by dsimp [mean]; ring,
      Real.log_div (mul_pos (sub_pos.mpr uv) mn).ne' ep.ne',Real.log_mul (sub_pos.mpr uv).ne' mn.ne']
  have lg := eps_log_bound ep small
  have sep : |-ε*Real.log (v-u)-I|≤ |-ε*Real.log ((v^2-u^2)/(2*ε))-I|+ε*|Real.log mean|+ε*|Real.log ε| := by
    rw [exactLog]
    have eq : -ε*Real.log (v-u)-I=(-ε*(Real.log (v-u)+Real.log mean-Real.log ε)-I+ε*Real.log mean)+(-ε*Real.log ε) := by ring
    conv_lhs => rw [eq]
    exact (abs_add_le ..).trans (by rw [abs_mul,abs_neg,abs_of_pos ep]; apply add_le_add_left
                                    exact (abs_add_le ..).trans_eq (by rw [abs_mul,abs_of_pos ep]))
  have clock : Z/d+d*(ε/δ)+C*M≤Z/d+d/δ+C*M := by
    have raw := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right small delta.le) dp.le
    rw [mul_one_div] at raw; linarith only [raw]
  have coeff := mul_le_mul slope clock (by positivity) (by positivity : 0≤2*Real.sqrt ε)
  have posLog := Real.log_nonneg (le_max_left (1:ℝ) (C^2/2))
  have loss := mul_le_mul_of_nonneg_right ea posLog
  have mass := mul_le_mul logs ea ep.le kn
  have square := mul_le_mul_of_nonneg_left ea (sq_nonneg M)
  calc
    _ ≤ _ := sep
    _ ≤ _ := by dsimp only [K] at mass; change ε*|Real.log ε|≤2*a at lg
                dsimp only [a] at *; nlinarith only [estimate,coeff,loss,lg,mass,square]

end ClassicalLienard.Cap

