module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldSupport

public section

/-! Strict first-order action sign on a rising radius below the terminal
crest, uniform near the calibrated shape controls. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
set_option maxHeartbeats 800000

private theorem variation_sub_left (f g Q : ℝ[X]) (z : ℝ) :
    radialVariation (f-g) Q z=radialVariation f Q z-radialVariation g Q z := by
  unfold radialVariation
  rw [← intervalIntegral.integral_sub ((f*Q.derivative-f.derivative*Q).continuous.intervalIntegrable _ _)
    ((g*Q.derivative-g.derivative*Q).continuous.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr; intro x _
  simp only [derivative_sub,eval_sub,eval_mul]; ring

private theorem variation_sub_right (f P Q : ℝ[X]) (z : ℝ) :
    radialVariation f (P-Q) z=radialVariation f P z-radialVariation f Q z := by
  rw [sub_eq_add_neg,show -Q=C (-1)*Q by simp,radialVariation_add_right,radialVariation_C_right]; ring

private theorem difference_at_crest {e p : ℕ} (ep : 0<e) (pp : 0<p) (A : ℝ) :
    radialVariation (C A*X^e-C A*X^(e+8)) (X^p-X^(p+2)) 1=
      -4*A*((e:ℝ)/((e+p)*(e+p+2))-(e+8)/((e+8+p)*(e+10+p))) := by
  rw [variation_sub_left,variation_sub_right,variation_sub_right]
  have mon {i k : ℕ} (ip : 0 < i) (kp : 0<k) :
      radialVariation (C A*X^i) (X^k) 1=A*((k:ℝ)-i)/(k+i) := by
    simpa using radialVariation_monomial A 1 i k ip kp 1
  rw [mon ep pp,mon ep (by omega),mon (by omega) pp,mon (by omega) (by omega)]
  push_cast
  have non : 0<(e:ℝ) := by exact_mod_cast ep
  have pos : 0<(p:ℝ) := by exact_mod_cast pp
  field_simp
  ring

theorem calibrated_rising_action {P : ℝ[X]} {d : ℕ} (hd : 4≤d) (cp : 0<P.leadingCoeff)
    {z ω : ℝ} (zp : 1<z) (orient : 0<ω*P.coeff (d-1)) :
    ∃ a∈Ioo (0:ℝ) 1, ∃ δ>0, ∃ r>0, ∀ q u v : ℝ, u∈Ioo (-r) r → v∈Ioo (-r) r →
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ω*radialVariation g (oddJet P d (calibratedControls P d z q u v)) a< -δ := by
  let χ := P.coeff (d-1)
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  let e := d-2
  let A := P.leadingCoeff*d
  have ep : 0<e := by dsimp [e]; omega
  have er : 1≤(e:ℝ) := by exact_mod_cast ep
  have Ap : 0<A := mul_pos cp (by exact_mod_cast (show 0<d by omega))
  have gEq : g=C A*X^e-C A*X^(e+8) := by
    rw [show g=_ from crest_slope_poly (by omega : 2≤d) P.leadingCoeff,pow_add]
    dsimp [A,e]; ring
  let Tp := fun p : ℕ => X^p-(X^(p+2) : ℝ[X])
  have big (p : ℕ) (pp : 0<p) := difference_at_crest ep pp A
  have base : radialVariation g (Tp (e+1)) 1<0 := by
    rw [gEq,big _ (by omega)]
    apply mul_neg_of_neg_of_pos (by linarith only [Ap])
    apply sub_pos.mpr
    push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [er,sq_nonneg (e:ℝ)]
  have high : 0<radialVariation g (Tp (e+3)) 1 := by
    rw [gEq,big _ (by omega)]
    apply mul_pos_of_neg_of_neg (by linarith only [Ap])
    apply sub_neg.mpr
    push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [er,sq_nonneg (e:ℝ)]
  obtain ⟨κ,kp,u,v⟩ := calibrated_center_coefficients (by omega : 2≤d) cp zp
  let Q := oddJet P d (calibratedControls P d z 0 0 0)
  have eq : Q=C χ*(Tp (e+1)-C κ*Tp (e+3)) := by
    simp only [Q,Tp,oddJet,u,v,map_mul,map_neg,map_add,map_one,χ,
      show e+1=d-1 by dsimp [e]; omega,show e+3=d+1 by dsimp [e]; omega,
      show d-1+2=d+1 by omega,show d+1+2=d+3 by omega]; ring
  have atCrest : ω*radialVariation g Q 1<0 := by
    rw [eq,radialVariation_C_right,variation_sub_right,radialVariation_C_right,← mul_assoc]
    exact mul_neg_of_pos_of_neg orient (sub_neg.mpr (base.trans (mul_pos kp high)))
  have con : Continuous (fun a : ℝ => ω*radialVariation g Q a) := by
    have V : Continuous (radialVariation g Q) := intervalIntegral.continuous_primitive
      (fun a b => (g*Q.derivative-g.derivative*Q).continuous.intervalIntegrable a b) 0
    exact continuous_const.mul V
  obtain ⟨a,⟨small,pos⟩,past⟩ := ((((con.continuousAt.eventually_lt_const atCrest).and
    (eventually_gt_nhds zero_lt_one)).filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and self_mem_nhdsWithin).exists
  let f := fun t : ℝ×ℝ => ω*radialVariation g (oddJet P d (calibratedControls P d z 0 t.1 t.2)) a
  have cont : Continuous f := by
    simp only [f,oddJet,radialVariation_add_right,radialVariation_C_right,calibratedControls]
    fun_prop
  have neg : f (0,0)<0 := small
  obtain ⟨r,rp,all⟩ := Metric.eventually_nhds_iff.mp (cont.continuousAt.eventually_lt_const (show f (0,0)<f (0,0)/2 by linarith))
  refine ⟨a,⟨pos,past⟩,-(f (0,0)/2),by linarith only [neg],r,rp,?_⟩
  intro q u v hu hv
  have good := all (y := (u,v)) (by simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using max_lt (abs_lt.mpr hu) (abs_lt.mpr hv))
  dsimp only
  rw [neg_neg]
  exact good

end SparseLienard.R48Fold
