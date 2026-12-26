module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapGeometry
public import ClassicalLienard.CrestShooting
public import SparseLienard.PolynomialScaleFamily
public import SparseLienard.PreparationDilation

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology

def crestPolynomial (m : ℕ) (c : ℝ) : ℝ[X] :=
  C c*X^m*(1-C ((m:ℝ)/(m+2))*X^2)

@[simp] theorem crestPolynomial_eval (m : ℕ) (c x : ℝ) :
    (crestPolynomial m c).eval x=crest m c x := by simp [crestPolynomial,crest]

/-- Polynomial continuation of the normalized exterior field to inverse
radius zero, for both calibration parameters. -/
def chart (P : ℝ[X]) (m j : ℕ) (b t : ℝ) (w : ℝ×ℝ) : ℝ[X] :=
  specialize (scaleFamily P.eraseLead (crestPolynomial m P.leadingCoeff) m 1) t +
    C (t^(m-j)) * (monomial (j+2) (w.1+w.2-b)-monomial (j+4) w.1)

theorem chart_eval (P : ℝ[X]) (m j : ℕ) (b t x : ℝ) (w : ℝ×ℝ) :
    (chart P m j b t w).eval x=crest m P.leadingCoeff x+dilatedRemainder P.eraseLead m t x+
      t^(m-j)*((w.1+w.2-b)*x^(j+2)-w.1*x^(j+4)) := by
  simp only [chart,eval_add,eval_mul,eval_C,eval_sub,eval_monomial,scaleFamily_eval,crestPolynomial_eval,div_one]

theorem chart_zero {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m) (w : ℝ×ℝ) (b : ℝ) :
    chart P m j b 0 w=crestPolynomial m P.leadingCoeff := by
  have d : P.eraseLead.natDegree < m := by have := P.eraseLead_natDegree_le; omega
  simp only [chart,scaleFamily_zero d,zero_pow (show m-j≠0 by omega),map_zero,zero_mul,add_zero]

/-- At every positive finite radius, the chart is the very same
polynomial as the physical cap in scaled coordinates. -/
theorem chart_scale {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    {R : ℝ} (rp : 0<R) (b x : ℝ) (w : ℝ×ℝ) :
    R^m*(chart P m j b R⁻¹ w).eval x=(exterior P m j P.leadingCoeff b R w.1 w.2).eval (R*x) := by
  let c := P.leadingCoeff
  have d : P.eraseLead.natDegree < m := by have := P.eraseLead_natDegree_le; omega
  have dec : P.eraseLead+C c*X^m=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  have val := congrArg (eval (R*x)) dec
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at val
  have powers : R^m*(R⁻¹)^(m-j)=R^j := by
    rw [show R^m=R^j*R^(m-j) by rw [← pow_add]; congr 1; omega, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ rp.ne'),mul_one]
  rw [chart_eval,dilatedRemainder_inverse d.le rp,exterior_eval_scaled _ _ _ _ _ _ _ _ rp]
  simp only [mul_div_cancel_left₀ x rp.ne',mul_add,← mul_assoc,powers]
  rw [show R^m*(P.eraseLead.eval (R*x)/R^m)=P.eraseLead.eval (R*x) by field_simp,← val]
  simp only [crest,pow_add,mul_pow,c]
  ring

theorem chart_eq_rescaled {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    {R : ℝ} (rp : 0<R) (b : ℝ) (w : ℝ×ℝ) :
    chart P m j b R⁻¹ w=rescaled (exterior P m j P.leadingCoeff b R w.1 w.2) R⁻¹ (R^m)⁻¹ := by
  apply Polynomial.funext
  intro x
  have yes := chart_scale degree jm rp b x w
  rw [eval_rescaled,div_inv_eq_mul,mul_comm x R,← yes,inv_mul_cancel_left₀ (pow_ne_zero _ rp.ne')]

theorem chart_focus {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2) {R : ℝ} (rp : 0<R) (b : ℝ) (w : ℝ×ℝ) :
    (chart P m j b R⁻¹ w).eval 0=0 ∧
    |(chart P m j b R⁻¹ w).derivative.eval 0|<2*Real.sqrt ((R/R^m)^2) := by
  rw [chart_eq_rescaled degree jm rp]
  have atOne : (exterior P m j P.leadingCoeff b R w.1 w.2).coeff 1=P.coeff 1 := by
    simp [exterior]
  have deriv : (exterior P m j P.leadingCoeff b R w.1 w.2).derivative.eval 0=P.derivative.eval 0 := by
    simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.zero_add,Nat.cast_zero,zero_add,mul_one] using atOne
  have speed := div_pos rp (pow_pos rp m)
  constructor
  · simp [zero]
  · rw [derivative_rescaled_eval,zero_div,deriv,show (R^m)⁻¹/R⁻¹=R/R^m by field_simp,
      abs_mul,abs_of_pos speed,Real.sqrt_sq speed.le,mul_comm (2:ℝ)]
    exact mul_lt_mul_of_pos_left focus speed

theorem chart_uniform {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m) (even : Even m)
    (b M cut : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ x∈Icc 0 cut, |(chart P m j b R⁻¹ w).eval (σ*x)-crest m P.leadingCoeff x|<η := by
  let K := (Icc (-M) M ×ˢ Icc (-M) M) ×ˢ Icc 0 cut
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have side (σ : ℝ) (unit : σ=1 ∨ σ= -1) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ q∈K, |(chart P m j b t q.1).eval (σ*q.2)-crest m P.leadingCoeff q.2|<η := by
    let f := fun z : ℝ×((ℝ×ℝ)×ℝ) => (chart P m j b z.1 z.2.1).eval (σ*z.2.2)-crest m P.leadingCoeff z.2.2
    have cont : Continuous f := by
      simp only [f,chart_eval,crest,dilatedRemainder]
      fun_prop
    apply compact.eventually_forall_of_forall_eventually
    intro q _
    have v : f (0,q)=0 := by
      rw [show f (0,q)=(chart P m j b 0 q.1).eval (σ*q.2)-crest m P.leadingCoeff q.2 from rfl,
        chart_zero degree jm,crestPolynomial_eval]
      rcases unit with rfl|rfl
      · simp
      · simp [crest,even.neg_pow]
    exact cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa only [v,abs_zero] using ep)
  filter_upwards [tendsto_inv_atTop_zero.eventually ((side 1 (.inl rfl)).and (side (-1) (.inr rfl)))] with R close
  intro w hw σ unit x hx
  rcases unit with rfl|rfl
  · exact close.1 (w,x) ⟨hw,hx⟩
  · exact close.2 (w,x) ⟨hw,hx⟩

end ClassicalLienard.Cap
