module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestSkew
public import SparseLienard.UniformDescentAction

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
set_option maxHeartbeats 700000

/-- The odd perturbation after factoring the entire power R⁻ᵍ. -/
def jetPolynomial (P : ℝ[X]) (j : ℕ) (b t : ℝ) (w : ℝ×ℝ) :=
  C b*X^j+C (w.1+w.2-b)*X^(j+2)+C (-w.1)*X^(j+4)+
    ∑ i∈(oddBlock P).eraseLead.support, C ((oddBlock P).eraseLead.coeff i*t^(j-i))*X^i

@[simp] theorem jetPolynomial_eval (P : ℝ[X]) (j : ℕ) (b t x : ℝ) (w : ℝ×ℝ) :
    (jetPolynomial P j b t w).eval x=oddJet P j b t w x := by
  simp only [jetPolynomial,oddJet,dilatedRemainder,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum,neg_mul]; ring

theorem jetPolynomial_smooth (P : ℝ[X]) (j : ℕ) (b : ℝ) :
    SmoothPoly (fun p : ℝ×(ℝ×ℝ) => jetPolynomial P j b p.1 p.2) := by
  apply SmoothPoly.add
  · exact .add (.add (.fixed _) (.weight _ (by fun_prop) (.fixed _))) (.weight _ (by fun_prop) (.fixed _))
  · apply SmoothPoly.sum
    intro i _
    exact .weight _ (by fun_prop) (.fixed _)

theorem chart_pair {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m) (even : Even m)
    (jo : Odd j) (jp : 0<j) (nz : P.coeff j≠0) (high : ∀ i, j < i → Odd i → P.coeff i=0)
    {R : ℝ} (rp : 0<R) (w : ℝ×ℝ) :
    radialChart P m j (P.coeff j) 1 R⁻¹ w=radialChart P m j (P.coeff j) (-1) R⁻¹ w+
      C (2/R^(m-j))*jetPolynomial P j (P.coeff j) R⁻¹ w := by
  apply Polynomial.funext; intro x
  have eq := chart_difference degree jm even jo jp nz high rp w x
  simp only [eval_add,eval_C_mul,radialChart_eval,one_mul,neg_one_mul,jetPolynomial_eval]
  field_simp; simp only [one_div] at *; linarith only [eq]

theorem jetPolynomial_zero {P : ℝ[X]} {j : ℕ} (jo : Odd j) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (w : ℝ×ℝ) (x : ℝ) :
    (jetPolynomial P j (P.coeff j) 0 w).eval x=skew j (P.coeff j) w.1 x+w.2*x^(j+2) := by
  have jp : 0<j := jo.pos
  obtain ⟨deg,_⟩ := oddBlock_degree jo nz high
  have below : (oddBlock P).eraseLead.natDegree<j := by have := (oddBlock P).eraseLead_natDegree_le; omega
  rw [jetPolynomial_eval,oddJet,dilatedRemainder_zero below]; dsimp [skew]; rw [pow_add x j 2,pow_add x j 4]; ring

private theorem divided {Q : ℝ[X]} (flat : Q.derivative.eval 0=0) (x : ℝ) :
    Q.derivative.eval x=x*Q.derivative.divX.eval x := by
  have eq := congrArg (eval x) Q.derivative.X_mul_divX_add
  simpa only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,flat,add_zero] using eq.symm

theorem jet_slope {P : ℝ[X]} {j : ℕ} (jp : 1<j) (jo : Odd j) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (w : ℝ×ℝ) (x : ℝ) :
    let J := jetPolynomial P j (P.coeff j) 0 w
    J.derivative.eval x=x*J.derivative.divX.eval x := by
  intro J
  have eq : J=C (P.coeff j)*X^j+C (w.1+w.2-P.coeff j)*X^(j+2)+C (-w.1)*X^(j+4) := by
    apply Polynomial.funext; intro x
    rw [jetPolynomial_zero jo nz high]; simp only [eval_add,eval_C,eval_pow,eval_X,eval_mul,skew,pow_add]; ring
  apply divided _ x
  rw [eq]; simp [derivative_add,derivative_X_pow,zero_pow (by omega : j-1≠0)]

theorem crest_divided {m : ℕ} (gm : 2 ≤ m) (c x : ℝ) :
    (crestPolynomial m c).derivative.eval x=x*(crestPolynomial m c).derivative.divX.eval x :=
  divided (by simp only [crestPolynomial_first gm,zero_mul]) x

theorem crestSlope_eval {m : ℕ} (gm : 2 ≤ m) {c x : ℝ} (xp : x≠0) :
    (crestPolynomial m c).derivative.divX.eval x=slope m c x := by
  exact mul_left_cancel₀ xp ((crest_divided gm c x).symm.trans (crestPolynomial_first gm c x))

/-- The first variation at zero vertical control is exactly V from the
paper; continuity in both controls lets the vertical faces shrink. -/
def jetVariation (P : ℝ[X]) (m j : ℕ) (v : ℝ) (w : ℝ×ℝ) :=
  let g := (crestPolynomial m P.leadingCoeff).derivative.divX
  let J := jetPolynomial P j (P.coeff j) 0 w
  radialVariation g J v-radialVariation g J 1

attribute [local irreducible] jetPolynomial crestPolynomial radialVariation

theorem jetVariation_continuous (P : ℝ[X]) (m j : ℕ) (v : ℝ) :
    Continuous (jetVariation P m j v) := by
  let g := (crestPolynomial m P.leadingCoeff).derivative.divX
  have js := jetPolynomial_smooth P j (P.coeff j)
  have map : Continuous (fun w : ℝ×ℝ => ((0:ℝ),w)) := continuous_const.prodMk continuous_id
  have cv := (js.radialVariation_continuous g v).comp map
  have ca := (js.radialVariation_continuous g 1).comp map
  exact cv.sub ca

theorem jetVariation_axis {P : ℝ[X]} {m j : ℕ} (gm : 2 ≤ m) (jo : Odd j) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) {v : ℝ} (vp : 1≤v) (lam : ℝ) :
    jetVariation P m j v (lam,0)=variation m j P.leadingCoeff (P.coeff j) lam v := by
  let g := (crestPolynomial m P.leadingCoeff).derivative.divX
  let J := jetPolynomial P j (P.coeff j) 0 (lam,0)
  let V := g*J.derivative-g.derivative*J
  have adj := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (V.continuous.intervalIntegrable 0 1) (V.continuous.intervalIntegrable 1 v)
  unfold jetVariation radialVariation
  change (∫ x in (0:ℝ)..v,V.eval x)-(∫ x in (0:ℝ)..1,V.eval x)=_
  rw [show (∫ x in (0:ℝ)..v,V.eval x)-(∫ x in (0:ℝ)..1,V.eval x)=∫ x in (1:ℝ)..v,V.eval x by linarith only [adj]]
  apply intervalIntegral.integral_congr; intro x hx
  rw [uIcc_of_le vp] at hx
  have xp := zero_lt_one.trans_le hx.1
  have evalJ (x : ℝ) : J.eval x=skew j (P.coeff j) lam x := by simpa only [zero_mul,add_zero] using jetPolynomial_zero jo nz high (lam,0) x
  have dg : g.derivative.eval x=deriv (slope m P.leadingCoeff) x := by
    rw [← (g.hasDerivAt x).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [eventually_ne_nhds xp.ne'] with u ne using crestSlope_eval gm ne
  have dJ : J.derivative.eval x=deriv (skew j (P.coeff j) lam) x := by rw [← (J.hasDerivAt x).deriv,funext evalJ]
  simp only [V,eval_sub,eval_mul,dJ,dg,evalJ,g,crestSlope_eval gm xp.ne']

end ClassicalLienard.Cap

