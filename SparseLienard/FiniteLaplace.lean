module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! Finite Laplace estimate with explicit uniform and local errors. -/

@[expose] public section
noncomputable section
namespace SparseLienard
open Set MeasureTheory

/-- A global lower bound for the true exponent and a local upper bound on
one ε-long segment give a two-sided bound for its finite log integral. -/
theorem finite_laplace_sandwich_on_cut {J : ℝ → ℝ} {a b x ε K δ m L : ℝ} (one : 1 ≤ L) (eps : 0 < ε)
    (long : ε ≤ b-a) (short : b-a ≤ L) (hx : x ∈ Icc a b) (k : 0 ≤ K)
    (jc : ContinuousOn J (Icc a b)) (lower : ∀ t ∈ Icc a b, m-δ ≤ ε*J t)
    (upper : ∀ t ∈ Icc a b, |t-x| ≤ ε → ε*J t ≤ m+δ+K*ε) :
    |-ε*Real.log (∫ t in a..b, Real.exp (-J t))-m| ≤
      δ+K*ε+ε*(|Real.log ε|+Real.log L) := by
  let f := fun t => Real.exp (-J t)
  let V := ∫ t in a..b, f t
  let u := min x (b-ε)
  let lo := Real.exp (-(m+δ+K*ε)/ε)
  let hi := Real.exp (-(m-δ)/ε)
  have ab := hx.1.trans hx.2
  have au : a ≤ u := le_min hx.1 (by linarith)
  have ub : u+ε ≤ b := by dsimp [u]; linarith [min_le_right x (b-ε)]
  have ux : u ≤ x := min_le_left _ _
  have xu : x ≤ u+ε := by
    rcases le_total x (b-ε) with left|right
    · simp only [u,min_eq_left left]; linarith
    · simp only [u,min_eq_right right]; linarith [hx.2]
  have span : u ≤ u+ε := le_add_of_nonneg_right eps.le
  have subset := Icc_subset_Icc au ub
  have fc : ContinuousOn f (Icc a b) := Real.continuous_exp.comp_continuousOn jc.neg
  have big (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ hi := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ eps).mpr
    linarith only [lower t ht]
  have small (t : ℝ) (ht : t ∈ Icc u (u+ε)) : lo ≤ f t := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ eps).mpr
    have near : |t-x| ≤ ε := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    linarith only [upper t (subset ht) near]
  have top : V ≤ L*hi := by
    have bound := intervalIntegral.integral_mono_on (μ := volume) ab (fc.intervalIntegrable_of_Icc ab)
      (intervalIntegrable_const (c := hi)) big
    rw [intervalIntegral.integral_const,smul_eq_mul] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right short (Real.exp_pos _).le)
  have bot : ε*lo ≤ V := by
    have bound := intervalIntegral.integral_mono_on (μ := volume) span (intervalIntegrable_const (c := lo))
      ((fc.mono subset).intervalIntegrable_of_Icc span) small
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at bound
    exact bound.trans (intervalIntegral.integral_mono_interval au span ub
      (.of_forall fun t => (Real.exp_pos _).le) (fc.intervalIntegrable_of_Icc ab))
  have botlog := Real.log_le_log (mul_pos eps (Real.exp_pos _)) bot
  have toplog := Real.log_le_log ((mul_pos eps (Real.exp_pos _)).trans_le bot) top
  simp only [hi,Real.log_mul eps.ne' (Real.exp_pos _).ne',
    Real.log_mul (zero_lt_one.trans_le one).ne' (Real.exp_pos _).ne',Real.log_exp] at botlog toplog
  have lo' := mul_le_mul_of_nonneg_left botlog eps.le
  have hi' := mul_le_mul_of_nonneg_left toplog eps.le
  field_simp [eps.ne'] at lo' hi'
  change |-ε*Real.log V-m| ≤ _
  apply abs_le.mpr
  constructor
  · nlinarith only [hi',mul_nonneg k eps.le,mul_nonneg eps.le (abs_nonneg (Real.log ε))]
  · nlinarith only [lo',mul_le_mul_of_nonneg_left (neg_abs_le (Real.log ε)) eps.le,
      mul_nonneg eps.le (Real.log_nonneg one)]

/-- The previously used length-three form for the finite table. -/
theorem finite_laplace_sandwich {J : ℝ → ℝ} {a b x ε K δ m : ℝ} (eps : 0 < ε)
    (long : ε ≤ b-a) (short : b-a ≤ 3) (hx : x ∈ Icc a b) (k : 0 ≤ K)
    (jc : ContinuousOn J (Icc a b)) (lower : ∀ t ∈ Icc a b, m-δ ≤ ε*J t)
    (upper : ∀ t ∈ Icc a b, |t-x| ≤ ε → ε*J t ≤ m+δ+K*ε) :
    |-ε*Real.log (∫ t in a..b, Real.exp (-J t))-m| ≤ δ+K*ε+ε*(|Real.log ε|+Real.log 3) :=
  finite_laplace_sandwich_on_cut (by norm_num) eps long short hx k jc lower upper

/-- A minimum of I controls a log integral of the true rate J. The
lower estimate uses an ε-long subinterval containing a minimizing turn. -/
theorem finite_laplace_bound {J I : ℝ → ℝ} {a b x ε K δ : ℝ} (eps : 0 < ε)
    (long : ε ≤ b-a) (short : b-a ≤ 3) (hx : x ∈ Icc a b) (k : 0 ≤ K)
    (jc : ContinuousOn J (Icc a b)) (least : ∀ t ∈ Icc a b, I x ≤ I t)
    (approx : ∀ t ∈ Icc a b, |ε*J t-I t| ≤ δ)
    (atMin : ∀ t ∈ Icc a b, |t-x| ≤ ε → I t-I x ≤ K*ε) :
    |-ε*Real.log (∫ t in a..b, Real.exp (-J t))-I x| ≤
      δ+K*ε+ε*(|Real.log ε|+Real.log 3) := by
  apply finite_laplace_sandwich eps long short hx k jc
  · intro t ht; linarith only [(abs_le.mp (approx t ht)).1,least t ht]
  · intro t ht near; linarith only [(abs_le.mp (approx t ht)).2,atMin t ht near]

end SparseLienard
