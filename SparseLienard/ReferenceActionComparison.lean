module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ReferenceLegBounds

public section

/-! Variation of the exact transport kernel along a descending reference
leg. The endpoint terms and the derivative of the descending slope have
bounds independent of the restoring strength. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory
set_option maxHeartbeats 650000

theorem abs_log_of_bounds {l x u : ℝ} (lp : 0<l) (lo : l≤x) (hi : x≤u) :
    |Real.log x|≤|Real.log l|+|Real.log u| := by
  apply abs_le.mpr
  constructor <;> linarith only [Real.log_le_log lp lo,Real.log_le_log (lp.trans_le lo) hi,
    neg_abs_le (Real.log l),le_abs_self (Real.log u),abs_nonneg (Real.log l),abs_nonneg (Real.log u)]

theorem UpperTurnGraph.reference_action_error {φ ε B h} (G : UpperTurnGraph φ ε B h) (ep : 0<ε)
    (fc : ContinuousOn φ (Icc 0 B)) {ν v : ℝ → ℝ} {a b c U M M₁ : ℝ}
    (ab : a≤b) (ap : 0≤a) (before : b<B) (cp : 0<c)
    (vc : ContinuousOn ν (Icc a b)) (dφ : ∀ x∈Ioo a b, HasDerivAt φ (-ν x) x)
    (dv : ∀ x∈Ioo a b, HasDerivAt ν (v x) x)
    (bound : ∀ x∈Icc a b, |ν x|≤M) (slope : ∀ x∈Ioo a b, |v x|≤M₁)
    (floor : ∀ x∈Icc a b, c*ε≤G.gap x) (ceiling : ∀ x∈Icc a b, G.gap x≤U*ε)
    {J : ℝ → ℝ} (jc : Continuous J) (jet : ∀ x∈Ioo a b, HasDerivAt J (ε/G.gap x^2) x) :
    |J b-J a-(∫ x in a..b, ν x^2)/ε|≤M₁*U*(b-a)+2*(|Real.log c|+|Real.log U|+M*U) := by
  let I := Icc a b
  have into : I⊆Icc 0 B := Icc_subset_Icc ap before.le
  have zc := (G.gap_continuous fc).mono into
  have zp (x : ℝ) (hx : x∈I) := G.gap_pos ⟨ap.trans hx.1,hx.2.trans_lt before⟩
  let z := fun x => G.gap x/ε
  have scaled (x : ℝ) (hx : x∈I) : c≤z x ∧ z x≤U :=
    ⟨(le_div_iff₀ ep).mpr (floor x hx),(div_le_iff₀ ep).mpr (ceiling x hx)⟩
  let C := fun x => Real.log (z x)+ν x*z x
  have cc : ContinuousOn C I := ((zc.div_const ε).log (fun x hx => (div_pos (zp x hx) ep).ne')).add (vc.mul (zc.div_const ε))
  have size (x : ℝ) (hx : x∈I) : |C x|≤|Real.log c|+|Real.log U|+M*U := by
    have zs := scaled x hx
    have pos := cp.trans_le zs.1
    have prod : |ν x*z x|≤M*U := by
      rw [abs_mul,abs_of_pos pos]; exact mul_le_mul (bound x hx) zs.2 pos.le ((abs_nonneg _).trans (bound x hx))
    exact (abs_add_le ..).trans (add_le_add (abs_log_of_bounds cp zs.1 zs.2) prod)
  obtain ⟨K,kc,kd⟩ := interval_primitive ab (vc.pow 2)
  let f := fun x => J x-K x/ε+C x
  have fcont : ContinuousOn f I := (jc.continuousOn.sub (kc.continuousOn.div_const _)).add cc
  have fd (x : ℝ) (hx : x∈Ioo a b) : HasDerivAt f (v x*z x) x := by
    have loc : x∈I := ⟨hx.1.le,hx.2.le⟩
    have g' := G.gap_deriv ⟨ap.trans_lt hx.1,hx.2.trans before⟩ (dφ x hx)
    have z' : HasDerivAt z ((ν x-ε/G.gap x)/ε) x := g'.div_const ε
    have dC := (z'.log (div_pos (zp x loc) ep).ne').add ((dv x hx).mul z')
    convert! ((jet x hx).sub ((kd x loc).div_const ε)).add dC using 1
    simp only [Pi.pow_apply, z]; field_simp [ep.ne',(zp x loc).ne']; ring
  have val := interval_increment_bound ab fcont fd (fun x hx => by
    have loc : x∈I := ⟨hx.1.le,hx.2.le⟩
    rw [abs_mul,abs_of_pos (cp.trans_le (scaled x loc).1)]
    exact mul_le_mul (slope x hx) (scaled x loc).2 (div_pos (zp x loc) ep).le ((abs_nonneg _).trans (slope x hx)))
  have action := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := K) ab kc.continuousOn
    (fun x hx => kd x ⟨hx.1.le,hx.2.le⟩) ((vc.pow 2).intervalIntegrable_of_Icc ab)
  simp only [Pi.pow_apply] at action
  rw [action]
  have combine : J b-J a-(K b-K a)/ε=f b-f a+C a-C b := by dsimp only [f]; ring
  rw [combine]
  linarith only [abs_sub (f b-f a+C a) (C b),abs_add_le (f b-f a) (C a),val,
    size a (left_mem_Icc.mpr ab),size b (right_mem_Icc.mpr ab)]

end SparseLienard
