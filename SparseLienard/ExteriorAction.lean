module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingDerivative
public import SparseLienard.IncomingIntercept

public section

/-! Exterior action of an actual incoming graph. In radius coordinates the
square-slope energy in potential `u=r²/2` has density `ε² r/(q-y)²`. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
/-- Exact finite-interval identity for the incoming square-slope energy.
The boundary term keeps the actual gaps at both ends of the cut. -/
theorem InwardGraphOn.energy_on_cut {q q' y : ℝ → ℝ} {ε a b : ℝ}
    (Y : InwardGraphOn q ε (Icc a b) y) (ab : a≤b) (qc : ContinuousOn q (Icc a b))
    (dc : ContinuousOn q' (Icc a b)) (dq : ∀ x ∈ Ioo a b, HasDerivAt q (q' x) x) :
    (∫ x in a..b, ε^2*x/(q x-y x)^2) = (∫ x in a..b, ε*q' x/(q x-y x)) -
      ε*(Real.log (q b-y b)-Real.log (q a-y a)) := by
  let g := fun x => q x-y x
  have gc : ContinuousOn g (Icc a b) := qc.sub Y.continuous
  have nz (x : ℝ) (hx : x ∈ Icc a b) := (sub_pos.mpr (Y.below x hx)).ne'
  have ac : ContinuousOn (fun x => ε*q' x/g x) (Icc a b) :=
    (continuousOn_const.mul dc).div gc nz
  have ec : ContinuousOn (fun x => ε^2*x/(g x)^2) (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).div (gc.pow 2) (fun x hx => pow_ne_zero 2 (nz x hx))
  have calcInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
    (continuousOn_const.mul (gc.log nz) : ContinuousOn (fun x => ε*Real.log (g x)) (Icc a b))
    (f' := fun x => ε*q' x/g x-ε^2*x/(g x)^2) (by
      intro x hx
      have xm : x ∈ interior (Icc a b) := by rwa [interior_Icc]
      convert! (((dq x hx).sub (Y.equation x xm)).log (nz x (interior_subset xm))).const_mul ε using 1
      dsimp only [g]; field_simp [nz x (interior_subset xm)]; simp only [Pi.sub_apply]; ring)
    ((ac.sub ec).intervalIntegrable_of_Icc ab)
  rw [intervalIntegral.integral_sub (ac.intervalIntegrable_of_Icc ab) (ec.intervalIntegrable_of_Icc ab)] at calcInt
  change (∫ x in a..b, ε*q' x/(q x-y x)) - (∫ x in a..b, ε^2*x/(q x-y x)^2) =
    ε*Real.log (q b-y b)-ε*Real.log (q a-y a) at calcInt
  linarith only [calcInt]

/-- The height derivative accounts for the full exterior energy of the
literal incoming solution. -/
theorem IncomingFamily.log_deriv_energy {q : ℝ → ℝ} {ε c d K : ℝ}
    (F : IncomingFamily q ε) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε)
    (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ q x) (h : ℝ) :
    -ε*Real.log (deriv F.intercept h) = ∫ x in Ioi 0, ε^2*x/(q x-F.curve h x)^2 := by
  rw [(F.intercept_hasDerivAt qc he hc hd tail h).deriv,Real.log_exp,neg_mul_neg]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by ring

/-- Explicit quadratic-in-`ε` control of the discarded energy beyond a
cut, uniform over every prescribed height below `H`. -/
theorem IncomingGraph.energy_tail {q y : ℝ → ℝ} {ε c d K h H R : ℝ}
    (Y : IncomingGraph q ε h y) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε) (hc : 0<c)
    (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ q x) (kr : K≤R) (rp : 0<R)
    (cap : h≤H) (tall : 2*H≤c*R^d) :
    0 ≤ (∫ x in Ioi R, ε^2*x/(q x-y x)^2) ∧
      (∫ x in Ioi R, ε^2*x/(q x-y x)^2) ≤ 4*ε^2/(c^2*(2*d-2))*R^(2-2*d) := by
  let f := fun x : ℝ => ε^2*x/(q x-y x)^2
  have nn (x : ℝ) (hx : R<x) : 0≤f x :=
    div_nonneg (mul_nonneg (sq_nonneg _) (rp.trans hx).le) (sq_nonneg _)
  have ei : IntegrableOn f (Ioi R) := by
    have total : IntegrableOn (fun x => ε*inwardTransportDensity q y y ε x) (Ioi 0) :=
      (Y.transportDensity_integrable Y qc he hc hd tail).const_mul ε
    have bound := total.mono_set (show Ioi R ⊆ Ioi 0 from fun _ hx => rp.trans hx)
    apply bound.congr_fun _ measurableSet_Ioi
    intro x _
    dsimp [f,inwardTransportDensity]; ring
  have ex : 1-2*d < -1 := by linarith
  have pi := (integrableOn_Ioi_rpow_of_lt ex rp).const_mul (4*ε^2/c^2)
  refine ⟨integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono nn),?_⟩
  have point (x : ℝ) (hx : x ∈ Ioi R) : f x ≤ 4*ε^2/c^2*x^(1-2*d) := by
    have xp := rp.trans hx
    have den := sub_pos.mpr (Y.graph.below x xp.le)
    have powpos := Real.rpow_pos_of_pos xp d
    have mon := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le hx.le (by linarith : 0≤d)) hc.le
    have gap : c*x^d ≤ 2*(q x-y x) := by linarith [Y.le_height he xp.le,tail x (kr.trans hx.le)]
    have sq := pow_le_pow_left₀ (mul_pos hc powpos).le gap 2
    have poweq : x^(1-2*d)=x/(x^d)^2 := by
      rw [Real.rpow_sub xp,Real.rpow_one, mul_comm (2:ℝ) d, Real.rpow_mul xp.le, Real.rpow_two]
    rw [poweq]
    calc
      f x ≤ 4*(ε^2*x)/(c*x^d)^2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos den) (sq_pos_of_pos (mul_pos hc powpos))).mpr
        nlinarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg ε) xp.le)]
      _ = _ := by ring
  have le := integral_mono_ae ei pi ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono point)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt ex rp,show 1-2*d+1=2-2*d by ring] at le
  have ratio (v : ℝ) : -v/(2-2*d) = v/(2*d-2) := by
    rw [show 2-2*d = -(2*d-2) by ring,neg_div_neg_eq]
  rw [ratio] at le
  exact le.trans_eq (by rw [← div_div (4*ε^2) (c^2) (2*d-2)]; ring)

end SparseLienard
