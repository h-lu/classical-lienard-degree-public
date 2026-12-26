module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingRateError
public import SparseLienard.IncomingGap

public section

/-! Logarithmic form of an exponential gap estimate with a later
contraction strip and a short lower integration interval. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem log_gap_of_exponential_bounds {x I Z V D H k ε : ℝ}
    (he : 0<ε) (e1 : ε≤1) (zn : 0≤Z) (vn : 0≤V) (hn : 0≤H) (kp : 0<k) (cost : I≤D)
    (lo : ε*Real.exp (-(I+ε*V+Z)/ε)≤x)
    (hi : x≤H*Real.exp ((Z-I)/ε)+k*ε*Real.exp (-D/ε)) :
    |-ε*Real.log x-I|≤Z+ε*(V+|Real.log ε|+|Real.log (H+k)|) := by
  have den := add_pos_of_nonneg_of_pos hn kp
  have xp := (mul_pos he (Real.exp_pos _)).trans_le lo
  have expLe : Real.exp (-D/ε)≤Real.exp ((Z-I)/ε) := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) he.le)
  have term := mul_le_mul (mul_le_of_le_one_right kp.le e1) expLe (Real.exp_pos _).le kp.le
  have high : x≤(H+k)*Real.exp ((Z-I)/ε) := by linarith only [hi,term]
  have logsL := Real.log_le_log (mul_pos he (Real.exp_pos _)) lo
  have logsU := Real.log_le_log xp high
  rw [Real.log_mul he.ne' (Real.exp_ne_zero _),Real.log_exp] at logsL
  rw [Real.log_mul den.ne' (Real.exp_ne_zero _),Real.log_exp] at logsU
  have lower := mul_le_mul_of_nonneg_left logsL he.le
  have upper := mul_le_mul_of_nonneg_left logsU he.le
  field_simp at lower upper
  apply abs_le.mpr; constructor <;> nlinarith only [lower,upper,mul_nonneg he.le vn,
    mul_nonneg he.le (abs_nonneg (Real.log (H+k))),mul_nonneg he.le (abs_nonneg (Real.log ε)),
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (H+k))) he.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (Real.log ε)) he.le]

/-- The family of physical trajectories at the same profile and strength
satisfies the two needed exponential bounds once the common cutoff
trajectory is known. The action and error are evaluated on one cut. -/
theorem IncomingFamily.gap_at_common_cut {P g : ℝ[X]} {σ ε c d K A h H β b strip κ : ℝ}
    (F : IncomingFamily (fun x => P.eval (σ*x)) ε) {y : ℝ → ℝ}
    (Y : IncomingGraph (fun x => P.eval (σ*x)) ε H y)
    (divisible : X^2∣P) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x))
    (cut : 0<b-ordinaryLimit P ε σ ∧ (b-ordinaryLimit P ε σ)+(ordinaryLimit P ε σ-y 0)≤
      2*ε/κ*Real.exp (-strip/ε)) (ka : K≤A) (ap : 0<A) (tall : 2*H≤c*A^d)
    (hp : 0≤h) (room : h+ε≤H) (var : slopeVariation g A≤β) {Z : ℝ}
    (err : ∀ k∈Icc h (h+ε), cappedActionError (fun x => P.eval (σ*x)) (F.curve k) g ε c d A≤Z) :
    let I := cappedInwardAction (fun x => P.eval (σ*x)) g h A
    let gap := ordinaryLimit P ε σ-F.intercept h
    ε*Real.exp (-(I+ε*β+Z)/ε)≤gap ∧ gap≤H*Real.exp ((Z-I)/ε)+(2/κ)*ε*Real.exp (-strip/ε) := by
  let q := fun x : ℝ => P.eval (σ*x)
  have pc : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P 1
  have qc : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  have dg (x : ℝ) : HasDerivAt q (x*g.eval x) x := by
    rw [slope]; convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; simp; ring
  have same : F.intercept H=y 0 := (F.solves H).unique he.le qc.continuous.continuousOn Y (le_refl (0:ℝ))
  have ls := (F.intercept_increment_bounds qc.continuous.continuousOn he.le hc hd tail (show h≤h+ε by linarith)).1
  rw [add_sub_cancel_left] at ls
  have later := (F.solves (h+ε)).intercept_lt_ordinary divisible he unit hc hd tail
  change F.intercept (h+ε)<_ at later
  have left := (F.deriv_capped_bounds g qc dg he hc hd tail ka ap room tall).1
  have near := cappedInwardAction_height_lipschitz g qc ap.le (h+ε) h
  rw [show h-(h+ε) = -ε by ring,abs_neg,abs_of_pos he] at near
  have shift := (abs_le.mp near).2
  have errL := err (h+ε) ⟨by linarith,le_rfl⟩
  have errR := err h ⟨le_rfl,by linarith⟩
  let I := cappedInwardAction q g h A
  dsimp only
  constructor
  · have e : Real.exp (-(I+ε*β+Z)/ε)≤deriv F.intercept (h+ε) := by
      apply le_trans _ left; apply Real.exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ he.le
      dsimp only [I,q] at *; unfold slopeVariation at var
      linarith only [errL,shift,mul_le_mul_of_nonneg_left var he.le]
    linarith only [mul_le_mul_of_nonneg_left e he.le,ls,later]
  · have hh : h≤H := by linarith
    have r := (F.deriv_capped_bounds g qc dg he hc hd tail ka ap hh tall).2
    have e : deriv F.intercept h≤Real.exp ((Z-I)/ε) :=
      r.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_right errR _) he.le))
    have rt := (F.intercept_increment_bounds qc.continuous.continuousOn he.le hc hd tail hh).2
    have major := (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hh)).trans
      (mul_le_mul_of_nonneg_right (show H-h≤H by linarith) (Real.exp_pos _).le)
    rw [same] at rt
    have scaled : 2*ε/κ=(2/κ)*ε := by ring
    rw [scaled] at cut
    linarith only [rt,cut.1,cut.2,major]

end SparseLienard
