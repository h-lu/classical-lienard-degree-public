module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Exterior

@[expose] public section

/-! The first-order exterior match of Proposition 3.3. At zero second
control the action integrand factors as W(z)(bp+(p+2)λz²). -/
noncomputable section
namespace ClassicalLienard
open Set

def exteriorVariation (W : ℝ → ℝ) (B p lam v : ℝ) :=
  ∫ z in (1:ℝ)..v, W z*(B+p*lam*z^2)

/-- Cancellation at v selects a unique nonzero control. The integral
beyond v has the opposite sign to B = bp. -/
theorem calibrate_exterior_variation {W : ℝ → ℝ} (continuous : Continuous W)
    (positive : ∀ z > 1, 0 < W z) {B p v : ℝ} (bnz : B ≠ 0) (pp : 0 < p) (vp : 1 < v) :
    ∃ lam₀ : ℝ, B*lam₀ < 0 ∧ exteriorVariation W B p lam₀ v = 0 ∧
      (∀ lam, exteriorVariation W B p lam v = 0 → lam=lam₀) ∧
      ∀ u > v, B*exteriorVariation W B p lam₀ u < 0 := by
  let A := ∫ z in (1:ℝ)..v, W z
  let C := ∫ z in (1:ℝ)..v, W z*z^2
  have contC : Continuous (fun z => W z*z^2) := continuous.mul (continuous_id.pow _)
  have ap : 0 < A := intervalIntegral.integral_pos vp continuous.continuousOn
    (fun z hz => (positive z hz.1).le) ⟨v,right_mem_Icc.mpr vp.le,positive v vp⟩
  have cp : 0 < C := intervalIntegral.integral_pos vp contC.continuousOn
    (fun z hz => mul_nonneg (positive z hz.1).le (sq_nonneg z))
    ⟨v,right_mem_Icc.mpr vp.le,mul_pos (positive v vp) (sq_pos_of_pos (zero_lt_one.trans vp))⟩
  have weighted : C < A*v^2 := by
    have mid : (1:ℝ) < (1+v)/2 ∧ (1+v)/2 < v := by constructor <;> linarith
    have cmp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt vp
      contC.continuousOn (continuous.mul continuous_const).continuousOn
      (fun z hz => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hz.1.le) hz.2 2) (positive z hz.1).le)
      ⟨_,⟨mid.1.le,mid.2.le⟩,mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ mid.2 (zero_le_one.trans mid.1.le) (by decide : 2 ≠ 0)) (positive _ mid.1)⟩
    simpa only [Pi.mul_apply, intervalIntegral.integral_mul_const] using cmp
  have linear (lam : ℝ) : exteriorVariation W B p lam v = B*A+p*lam*C := by
    have eq (z : ℝ) : W z*(B+p*lam*z^2) = B*W z+(p*lam)*(W z*z^2) := by ring
    simp only [exteriorVariation,eq, intervalIntegral.integral_add ((continuous.const_mul B).intervalIntegrable ..)
      ((contC.const_mul _).intervalIntegrable ..), intervalIntegral.integral_const_mul, A,C]
  let lam₀ := -(B*A)/(p*C)
  have calibrated : exteriorVariation W B p lam₀ v = 0 := by rw [linear]; dsimp [lam₀]; field_simp; ring
  have anti : B*lam₀ < 0 := by
    have eq : B*lam₀ = -(B^2*A)/(p*C) := by dsimp [lam₀]; ring
    rw [eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero bnz) ap)) (mul_pos pp cp)
  refine ⟨lam₀,anti,calibrated,?_,?_⟩
  · intro lam hit
    rw [linear] at hit
    dsimp [lam₀]
    apply (eq_div_iff (mul_pos pp cp).ne').mpr
    linarith only [hit, show lam*(p*C)=p*lam*C by ring]
  · intro u vu
    let integrand := fun z => W z*(B+p*lam₀*z^2)
    have contI : Continuous integrand := by
      dsimp only [integrand]
      fun_prop
    have cut : exteriorVariation W B p lam₀ u = ∫ z in v..u, integrand z := by
      change (∫ z in (1:ℝ)..u, integrand z) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (contI.intervalIntegrable ..) (contI.intervalIntegrable ..)]
      change exteriorVariation W B p lam₀ v + _ = _
      simp [calibrated]
    have after (z : ℝ) (zv : v ≤ z) : B*integrand z < 0 := by
      have weight : C < A*z^2 := weighted.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans vp.le) zv 2) ap.le)
      have identity : B*integrand z = (B^2*W z)*(C-A*z^2)/C := by
        dsimp [integrand,lam₀]; field_simp; ring
      rw [identity]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (sq_pos_of_ne_zero bnz) (positive z (vp.trans_le zv))) (sub_neg.mpr weight)) cp
    rw [cut, ← intervalIntegral.integral_const_mul]
    have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt vu
      (contI.const_mul B).continuousOn (continuousOn_const (c := (0:ℝ)))
      (fun z hz => (after z hz.1.le).le) ⟨u,right_mem_Icc.mpr vu.le,after u vu.le⟩
    simpa using strict

/-- Both exponent gaps use the same squared-slope measure with the
positive factor z^(p-1) equal to one or to 1/z². On z≥1 the latter
can be written as an ordinary polynomial when m≥6. -/
def exteriorWeight (m g : ℕ) (c z : ℝ) :=
  (m:ℝ)*c*z^(2*m-3-g)*(1-z^2)^2

theorem classical_exterior_calibration {m g : ℕ} (hm : 6 ≤ m) (gap : g=1 ∨ g=3)
    {b c v : ℝ} (bnz : b ≠ 0) (cp : 0 < c) (vp : 1 < v) :
    let p := 2-(g:ℝ)
    let W := exteriorWeight m g c
    ∃ lam₀ : ℝ, (b*p)*lam₀ < 0 ∧ exteriorVariation W (b*p) (p+2) lam₀ v = 0 ∧
      (∀ lam, exteriorVariation W (b*p) (p+2) lam v = 0 → lam=lam₀) ∧
      ∀ u > v, (b*p)*exteriorVariation W (b*p) (p+2) lam₀ u < 0 := by
  apply calibrate_exterior_variation
  · unfold exteriorWeight; fun_prop
  · intro z zp
    have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have nz : 1-z^2 ≠ 0 := by nlinarith [sq_nonneg (z-1)]
    exact mul_pos (mul_pos (mul_pos mp cp) (pow_pos (zero_lt_one.trans zp) _)) (sq_pos_of_ne_zero nz)
  · apply mul_ne_zero bnz
    rcases gap with rfl | rfl <;> norm_num
  · rcases gap with rfl | rfl <;> norm_num
  · exact vp

end ClassicalLienard
