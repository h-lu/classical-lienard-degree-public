module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldSupport

public section

/-! The calibrated odd jet has a strictly signed action at a sufficiently
deep exterior level. Both controls can vary in a neighborhood of calibration. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
set_option maxHeartbeats 850000

private theorem exterior_jet_grows {d : ℕ} (hd : 2≤d) {c κ : ℝ} (cp : 0<c) (kp : 0<κ) :
    let Q := baseDirection d+C κ*tangent d
    let g := (crestPoly d c).derivative.divX
    ∀ Z : ℝ, ∃ z>Z, 0<radialVariation g Q z-radialVariation g Q 1 := by
  dsimp only
  let g := (crestPoly d c).derivative.divX
  let Q := baseDirection d+C κ*tangent d
  let f := g*Q.derivative-g.derivative*Q
  let B : ℝ[X] := C κ*X^2*(X^2-1)*(C 3*X^4+C 4*X^2+C 3)-(X^2-1+C 3*X^4+C 5*X^6)
  have ident : f=C (c*d)*(X^(d-2))^2*(X^2-1)^2*B := by
    change g*Q.derivative-g.derivative*Q=_
    have eq : g*Q.derivative-g.derivative*Q=(g*(baseDirection d).derivative-g.derivative*baseDirection d)+
        C κ*(g*(tangent d).derivative-g.derivative*tangent d) := by
      simp only [Q,derivative_add,derivative_C_mul]; ring
    rw [eq,show g*(baseDirection d).derivative-g.derivative*baseDirection d=_ from base_wronskian hd c,
      show g*(tangent d).derivative-g.derivative*tangent d=_ from tangent_wronskian hd c]
    dsimp only [B]; ring
  have deg : B.natDegree=8 := by dsimp only [B]; compute_degree <;> first | decide | positivity
  have lc : B.leadingCoeff=κ*3 := by rw [leadingCoeff,deg]; dsimp only [B]; compute_degree <;> decide
  have limit := B.tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [← natDegree_pos_iff_degree_pos,deg]; decide) (lc ▸ (mul_pos kp (by norm_num)).le)
  have dp : 0<c*d := mul_pos cp (by exact_mod_cast (show 0<d by omega))
  obtain ⟨M,tail⟩ := eventually_atTop.mp ((limit.eventually_ge_atTop 1).and (eventually_ge_atTop (2:ℝ)))
  intro Z
  let I := ∫ x in (1:ℝ)..M, f.eval x
  obtain ⟨z,⟨zZ,zM⟩,zI⟩ := (((eventually_gt_atTop Z).and (eventually_gt_atTop M)).and
    (eventually_gt_atTop (M-I/(c*d)))).exists
  have bound (x : ℝ) (hx : x∈Icc M z) : c*d≤f.eval x := by
    obtain ⟨b,large⟩ := tail x hx.1
    have x1 : 1≤x := by linarith
    have x2 : 1≤x^2-1 := by nlinarith only [large,sq_nonneg (x-2)]
    rw [ident]
    simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
    rw [mul_assoc (c*↑d),mul_assoc (c*↑d)]
    exact le_mul_of_one_le_right dp.le (by
      have h₁ := one_le_pow₀ (one_le_pow₀ x1 (n := d-2)) (n := 2)
      have h₂ := one_le_pow₀ x2 (n := 2)
      simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le h₁ (one_le_mul_of_one_le_of_one_le h₂ b))
  have integral := intervalIntegral.integral_mono_on (μ := volume) zM.le (continuous_const.intervalIntegrable M z)
    (f.continuous.intervalIntegrable M z) bound
  have join := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f.continuous.intervalIntegrable 1 M) (f.continuous.intervalIntegrable M z)
  have init := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f.continuous.intervalIntegrable 0 1) (f.continuous.intervalIntegrable 1 z)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at integral
  have cutoff : -I<(z-M)*(c*d) := by
    have := (div_lt_iff₀ dp).mp (show (-I)/(c*d)<z-M by rw [neg_div]; linarith only [zI])
    exact this
  refine ⟨z,zZ,?_⟩
  change 0<(∫ x in (0:ℝ)..z, f.eval x)-(∫ x in (0:ℝ)..1, f.eval x)
  dsimp only [I] at cutoff
  linarith only [cutoff,integral,join,init]

theorem calibrated_exterior_action {P : ℝ[X]} {d : ℕ} (hd : 2≤d) (cp : 0<P.leadingCoeff)
    {g₀ ω : ℝ} (gpos : 1<g₀) (orient : 0<ω*P.coeff (d-1)) (Z : ℝ) :
    ∃ z>Z, ∃ δ>0, ∃ r>0, ∀ q a b : ℝ, a∈Ioo (-r) r → b∈Ioo (-r) r →
      δ<ω*actionCoefficient P d (calibratedControls P d g₀ q a b) z := by
  let χ := P.coeff (d-1)
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  obtain ⟨κ,kp,u,v⟩ := calibrated_center_coefficients hd cp gpos
  let Q := baseDirection d+C κ*tangent d
  obtain ⟨z,zZ,positive⟩ := exterior_jet_grows hd cp kp Z
  have eq : oddJet P d (calibratedControls P d g₀ 0 0 0)=C χ*Q := by
    simp only [oddJet,u,v,χ,Q,baseDirection,tangent,map_mul,map_neg,map_add,map_one]; ring
  have value : actionCoefficient P d (calibratedControls P d g₀ 0 0 0) z=
      χ*(radialVariation g Q z-radialVariation g Q 1) := by
    simp only [actionCoefficient,eq,radialVariation_C_right,g]; ring
  let f := fun t : ℝ×ℝ => ω*actionCoefficient P d (calibratedControls P d g₀ 0 t.1 t.2) z
  have pos : 0<f (0,0) := by
    dsimp only [f]; rw [value,← mul_assoc]; exact mul_pos orient positive
  have cont : Continuous f := by
    simp only [f,actionCoefficient,oddJet,radialVariation_add_right,radialVariation_C_right,calibratedControls]
    fun_prop
  obtain ⟨r,rp,all⟩ := Metric.eventually_nhds_iff.mp (cont.continuousAt.eventually_const_lt (half_lt_self pos))
  exact ⟨z,zZ,_,half_pos pos,r,rp,fun q a b ha hb => all (y := (a,b)) (by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using max_lt (abs_lt.mpr ha) (abs_lt.mpr hb))⟩

end SparseLienard.R48Fold
