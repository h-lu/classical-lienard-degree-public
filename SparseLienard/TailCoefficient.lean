module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.StrictTailOrder
public import SparseLienard.VaryingOrdinary

public section

/-! Coefficient dependence of the literal ordinary limits. A subleading
monomial preserves a common tail on every bounded coefficient interval.
On opposite sides an odd monomial has opposite signs. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- The same lower power and radius work for every coefficient in a
bounded set, including on the reflected half-plane. -/
theorem power_tail_add_monomial {P : ℝ[X]} {σ c d K : ℝ} {m : ℕ} (unit : σ*σ=1)
    (hc : 0<c) (sub : (m:ℝ)<d) (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (B : ℝ) :
    ∃ R, ∀ x≥R, ∀ a : ℝ, |a|≤B → (c/2)*x^d ≤ (P+C a*X^m).eval (σ*x) := by
  have sa : |σ|=1 := by
    rcases mul_self_eq_one_iff.mp unit with e|e <;> simp [e]
  obtain ⟨R,all⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    ((tendsto_rpow_atTop (sub_pos.mpr sub)).eventually_ge_atTop (2*B/c)))).exists_forall_of_atTop
  refine ⟨R,?_⟩
  intro x rx a ha
  obtain ⟨xp,xk,grow⟩ := all x rx
  have split : x^d = x^(d-(m:ℝ))*x^m := by
    calc
      x^d = x^((d-(m:ℝ))+m) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add xp, Real.rpow_natCast]
  have dom : B*x^m≤c/2*x^d := by
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp grow) (pow_nonneg xp.le m)]
  have term : |a*(σ*x)^m|≤B*x^m := by
    rw [abs_mul,abs_pow,abs_mul,sa,one_mul,abs_of_pos xp]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg xp.le _)
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linarith [neg_abs_le (a*(σ*x)^m),tail x xk]

theorem add_monomial_double_zero {P : ℝ[X]} (divisible : X^2 ∣ P) {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    X^2 ∣ P+C a*X^m :=
  dvd_add divisible (dvd_mul_of_dvd_right (pow_dvd_pow X hm) _)

/-- Compact convergence in the coefficient gives continuous dependence
of the true infinite-launch ordinary intercept. -/
theorem ordinaryLimit_add_monomial_continuous {P : ℝ[X]} {ε σ c d K : ℝ} {m : ℕ}
    (divisible : X^2 ∣ P) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (hm : 2 ≤ m) (sub : (m:ℝ)<d) (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) :
    Continuous (fun a : ℝ => ordinaryLimit (P+C a*X^m) ε σ) := by
  apply continuous_iff_seqContinuous.mpr
  intro u a hu
  obtain ⟨B,ub⟩ := hu.abs.bddAbove_range
  obtain ⟨R,grow⟩ := power_tail_add_monomial unit hc sub tail (max B |a|)
  apply ordinary_limits_tendsto (add_monomial_double_zero divisible hm a)
    (fun n => add_monomial_double_zero divisible hm (u n)) he unit (half_pos hc) hd
    (fun x hx => grow x hx a (le_max_right _ _))
    (fun n x hx => grow x hx (u n) ((ub (mem_range_self n)).trans (le_max_left _ _)))
  intro A hA
  obtain ⟨v,hv,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hA)
    (((continuous_const.mul continuous_id).pow m).abs.continuousOn :
      ContinuousOn (fun x : ℝ => |(σ*x)^m|) (Icc 0 A))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η ep
  let N := |(σ*v)^m|+1
  have pos : 0<N := by dsimp [N]; positivity
  filter_upwards [Metric.tendsto_nhds.mp hu (η/N) (div_pos ep pos)] with n near
  intro x hx
  have size : |(σ*x)^m|≤N := (maxi hx).trans (le_add_of_nonneg_right zero_le_one)
  simp only [Real.dist_eq,eval_add,eval_mul,eval_C,eval_pow,eval_X,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  rw [Real.dist_eq,abs_sub_comm] at near
  exact (mul_le_mul_of_nonneg_left size (abs_nonneg _)).trans_lt ((lt_div_iff₀ pos).mp near)

/-- A positive radial coefficient change strictly raises the ordinary
limit on that side; changing the sign of the monomial reverses the order. -/
theorem ordinaryLimit_add_monomial_lt {P : ℝ[X]} {ε σ c d K a b : ℝ} {m : ℕ}
    (divisible : X^2 ∣ P) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (hm : 2 ≤ m) (sub : (m:ℝ)<d) (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x))
    (order : a*σ^m < b*σ^m) : ordinaryLimit (P+C a*X^m) ε σ < ordinaryLimit (P+C b*X^m) ε σ := by
  obtain ⟨R,grow⟩ := power_tail_add_monomial unit hc sub tail (max |a| |b|)
  apply ordinaryLimit_strict_of_profiles (add_monomial_double_zero divisible hm a)
    (add_monomial_double_zero divisible hm b) he unit (half_pos hc) hd
    (fun x hx => grow x hx a (le_max_left _ _)) (fun x hx => grow x hx b (le_max_right _ _))
  intro x xp
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,mul_pow,← mul_assoc,add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right order (pow_pos xp _)

/-- For an odd power, the physical right-minus-left limiting ordinary
gap is continuous and strictly increasing in its coefficient. -/
theorem odd_ordinary_gap_continuous_strictMono {P : ℝ[X]} {ε c d K : ℝ} {m : ℕ}
    (divisible : X^2 ∣ P) (he : 0<ε) (hc : 0<c) (hd : 2<d) (hm : 2 ≤ m) (sub : (m:ℝ)<d)
    (odd : Odd m) (right : ∀ x≥K, c*x^d ≤ P.eval x) (left : ∀ x≥K, c*x^d ≤ P.eval (-x)) :
    let Δ := fun a : ℝ => ordinaryLimit (P+C a*X^m) ε 1 - ordinaryLimit (P+C a*X^m) ε (-1)
    Continuous Δ ∧ StrictMono Δ := by
  have r : ∀ x≥K, c*x^d ≤ P.eval (1*x) := by simpa
  have l : ∀ x≥K, c*x^d ≤ P.eval ((-1)*x) := by simpa
  refine ⟨(ordinaryLimit_add_monomial_continuous divisible he (by norm_num) hc hd hm sub r).sub
    (ordinaryLimit_add_monomial_continuous divisible he (by norm_num) hc hd hm sub l),?_⟩
  intro a b lt
  exact sub_lt_sub (ordinaryLimit_add_monomial_lt divisible he (by norm_num) hc hd hm sub r (by simpa))
    (ordinaryLimit_add_monomial_lt divisible he (by norm_num) hc hd hm sub l (by simpa [odd.neg_one_pow]))

end SparseLienard
