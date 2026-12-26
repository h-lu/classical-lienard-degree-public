module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FixedLevelAction
public import SparseLienard.R48FoldRate

@[expose] public section

/-! The two moving regular endpoints in the variation of the terminal fold
action. The comparison functional is the signed polynomial first variation
at the descending zero of the limiting even profile. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
set_option maxHeartbeats 700000

def oddJet (P : ℝ[X]) (d : ℕ) (w : Controls) : ℝ[X] :=
  C (P.coeff (d-1))*X^(d-1)+C w.2.1*X^(d+1)+C w.2.2*X^(d+3)

theorem signed_jetPoly {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (ed : Even d)
    (md : m<d-1) (w : Controls) {σ : ℝ} (side : σ=1 ∨ σ= -1) :
    jetPoly P d m σ 0 w=C σ*oddJet P d w := by
  apply Polynomial.funext; intro x
  rw [jetPoly_eval,firstJet_zero degree md]
  have a := Nat.Even.sub_odd (by omega : 1≤d) ed (by decide : Odd 1)
  have b := ed.add_odd (by decide : Odd 1)
  have c := ed.add_odd (by decide : Odd 3)
  rcases side with rfl|rfl <;> simp [oddJet,a.neg_pow,b.neg_pow,c.neg_pow]
  ring

theorem radialVariation_C_right (g Q : ℝ[X]) (σ x : ℝ) :
    radialVariation g (C σ*Q) x=σ*radialVariation g Q x := by
  unfold radialVariation; rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro r _
  simp only [derivative_C_mul,eval_sub,eval_mul,eval_C]; ring

def actionCoefficient (P : ℝ[X]) (d : ℕ) (w : Controls) (z : ℝ) :=
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  radialVariation g (oddJet P d w) z-radialVariation g (oddJet P d w) 1

theorem crest_zero_in_cuts {d : ℕ} (hd : 1≤d) {c H : ℝ} (cp : 0<c) (D : DescendingCuts (crest d c) H) :
    ∃ z∈Ioo D.left D.right, crest d c z=0 ∧ ∀ x∈Icc D.left D.right, crest d c x=0 → x=z := by
  have cont : Continuous (crest d c) := by unfold crest; fun_prop
  obtain ⟨z,hz,eq⟩ := intermediate_value_Ioo' D.interval.le cont.continuousOn ⟨D.right_neg,D.left_pos⟩
  exact ⟨z,hz,eq,fun x hx hit => (crest_falls hd cp).injOn (show x∈Ici 1 from D.beyond.le.trans hx.1)
    (show z∈Ici 1 from (D.beyond.trans hz.1).le) (hit.trans eq.symm)⟩

/-- First variation at an arbitrary regular level of the even exterior profile.
The accepted physical turn-level error is little-o of the inverse scale. -/
theorem uniform_radial_level_action {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M σ : ℝ) (side : σ=1 ∨ σ= -1) {l r C z₀ v : ℝ} (beyond : 1<l)
    (lc : l≤C) (loc : z₀∈Icc l r) (level : crest d P.leadingCoeff z₀=v)
    {err : ℝ → ℝ} (flat : Tendsto err atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let Q := radial P d m σ R⁻¹ w
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ∀ G : RegularCrest Q l C, ∀ z∈Icc l r, |(Q.eval z-v)*R|≤err R →
      |(slopeIntegral Q.derivative.divX Q.derivative.divX G.radius z-slopeIntegral g g 1 z₀)*R-
        σ*actionCoefficient P d w z₀|<η := by
  let E := crestPoly d P.leadingCoeff
  let g := E.derivative.divX
  have hd : 1≤d := by omega
  have z1 := beyond.trans_le loc.1
  have slope (x : ℝ) : E.derivative.eval x=x*g.eval x := by
    dsimp only [g]
    rw [divX_eval_sub_axis,show E.derivative.eval 0=0 by simp [E,crest_derivative hd,zero_pow (by omega : d-1≠0)],sub_zero]
  have peak0 : g.eval 1=0 := by simpa [E,crest_derivative hd] using (slope 1).symm
  have reg : E.derivative.eval z₀≠0 := by
    rw [show E=crestPoly d P.leadingCoeff from rfl,crest_derivative hd]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (one_lt_pow₀ z1 (by decide : 8≠0)).ne)
  have simple : E.derivative.derivative.eval 1≠0 := by
    rw [show E=crestPoly d P.leadingCoeff from rfl,crest_curvature hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) cp.ne') (by exact_mod_cast (show d≠0 by omega))
  have factor (w : Controls) (x : ℝ) : (jetPoly P d m σ 0 w).derivative.eval x=x*(jetPoly P d m σ 0 w).derivative.divX.eval x := by
    have dv : X^2∣oddJet P d w := dvd_add (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
    have van := ((double_zero_iff _).mp (dvd_mul_of_dvd_right dv (Polynomial.C σ))).2
    rw [signed_jetPoly degree ed md w side,divX_eval_sub_axis,van,sub_zero]
  have ac := uniform_fixed_level_action (cut := C) (c := 1) (compact_controlBox lo hi M) (smooth_jetPoly P d m σ) slope
    (fun x hx ne => by simpa only [E,crestPoly_eval] using crest_strict_max hd cp hx.1 ne) peak0 simple
    (by simpa only [E,crestPoly_eval] using level : E.eval z₀=v) reg
    (fun x (hx : x∈Icc l r) eq => (crest_falls hd cp).injOn (show x∈Ici 1 from beyond.le.trans hx.1)
      (show z₀∈Ici 1 from z1.le) ((by simpa only [E,crestPoly_eval] using eq : crest d P.leadingCoeff x=v).trans level.symm))
    (fun w _ => factor w) tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono fun _ hr => (inv_pos.mpr hr).ne') flat ep
  filter_upwards [ac] with R each
  intro w hw
  dsimp only
  intro G z hz land
  have measured := each w hw G.radius ⟨G.pos.le,G.before.le.trans lc⟩ z hz
    (G.maximum 1 ⟨zero_le_one,beyond.le.trans lc⟩) G.critical (by simpa only [E,radial,div_inv_eq_mul] using land)
  simp only [signed_jetPoly degree ed md w side,radialVariation_C_right,← mul_sub,div_inv_eq_mul] at measured
  exact measured

theorem uniform_radial_action {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M h σ : ℝ) (side : σ=1 ∨ σ= -1) {H z₀ : ℝ} (D : DescendingCuts (crest d P.leadingCoeff) H)
    (loc : z₀∈Ioo D.left D.right) (zero : crest d P.leadingCoeff z₀=0) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let Q := radial P d m σ R⁻¹ w
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ∀ G : RegularCrest Q D.left D.cut, ∀ z∈Ioo D.left D.right, Q.eval z=h/R^d →
      |(slopeIntegral Q.derivative.divX Q.derivative.divX G.radius z-slopeIntegral g g 1 z₀)*R-
        σ*actionCoefficient P d w z₀|<η := by
  have flat : Tendsto (fun R : ℝ => |h/R^(d-1)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega)) :
      Tendsto (fun R : ℝ => h/R^(d-1)) atTop (𝓝 0)).abs
  filter_upwards [uniform_radial_level_action degree cp ed mm md lo hi M σ side D.beyond
    ((D.interval.trans D.separated).trans D.finite).le (Ioo_subset_Icc_self loc) zero flat ep,
    eventually_gt_atTop (0:ℝ)] with R each rp
  intro w hw
  dsimp only
  intro G z hz eq
  apply each w hw G z (Ioo_subset_Icc_self hz)
  rw [eq,sub_zero,show R^d=R^(d-1)*R by rw [← pow_succ]; congr 1; omega]
  apply le_of_eq; congr 1; field_simp

end SparseLienard.R48Fold
