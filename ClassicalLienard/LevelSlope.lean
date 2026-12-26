module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapUniformRatio
public import SparseLienard.LevelActionSecant

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
attribute [local irreducible] radialChart chart crestPolynomial
set_option maxHeartbeats 650000

private theorem joint_eval {F : ℝ×(ℝ×ℝ) → ℝ[X]} (family : SmoothPoly F) :
    Continuous (fun z : ℝ×((ℝ×ℝ)×ℝ) => (F (z.1,z.2.1)).eval z.2.2) := by
  let coords := fun z : ℝ×((ℝ×ℝ)×ℝ) => ((z.1,z.2.1),z.2.2)
  have coordC : Continuous coords := by dsimp [coords]; fun_prop
  exact family.eval.continuous.comp coordC

theorem zero_on_descent {m : ℕ} {c H : ℝ} (D : DescendingCuts (crest m c) H) :
    ∃ z∈Ioo D.left D.right, crest m c z=0 := by
  have h : Continuous (crest m c) := by unfold crest; fun_prop
  exact intermediate_value_Ioo' D.interval.le h.continuousOn
    (show (0:ℝ)∈Ioo (crest m c D.right) (crest m c D.left) from ⟨D.right_neg,D.left_pos⟩)

theorem fall_at_zero {m : ℕ} {c v : ℝ} (two : 2 ≤ m) (cp : 0<c) (past : 1<v) :
    0< -(crestPolynomial m c).derivative.eval v/v := by
  have vp := zero_lt_one.trans past
  have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [crestPolynomial_first two]
  apply div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg vp _)) vp
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos mp cp) (pow_pos vp _)) (sub_neg.mpr (one_lt_pow₀ past (by decide)))

/-- The divided slope at every small physical level tends uniformly to
the divided slope at the regular zero of the limiting crest, on both
degree families and regardless of their control values. -/
theorem slope_at_small_level {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (b M A σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H v : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) (hv : v∈Ioo D.left D.right) (vz : crest m P.leadingCoeff v=0)
    {η : ℝ} (ep : 0<η) :
    let κ := -(crestPolynomial m P.leadingCoeff).derivative.eval v/v
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ x∈Icc D.left D.right,
      let Q := radialChart P m j b σ R⁻¹ w
      |Q.eval x|≤A/R^m → |(-Q.derivative.eval x/x)-κ|<η := by
  intro κ
  let E := crestPolynomial m P.leadingCoeff
  let Q := radialChart P m j b σ
  let K := Icc (-M) M ×ˢ Icc (-M) M
  let f := fun z : ℝ×((ℝ×ℝ)×ℝ) => (Q z.1 z.2.1).eval z.2.2
  let g := fun z : ℝ×((ℝ×ℝ)×ℝ) => (Q z.1 z.2.1).derivative.eval z.2.2
  have smooth := radialChart_smooth P m j b σ
  have fc := joint_eval smooth
  have gc := joint_eval smooth.derivPoly
  change Continuous f at fc
  change Continuous g at gc
  have strict := (crest_geometry two cp).2.1
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ q∈K ×ˢ Icc D.left D.right,
      |-(Q t q.1).derivative.eval q.2/q.2-κ|<η ∨ A*t^m < |(Q t q.1).eval q.2| := by
    apply ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨w,x⟩ ⟨_,hx⟩
    have xp := (zero_lt_one.trans D.beyond).trans_le hx.1
    by_cases eq : x=v
    · subst x
      have den : ContinuousAt (fun z : ℝ×((ℝ×ℝ)×ℝ) => z.2.2) (0,w,v) := (continuous_snd.comp continuous_snd).continuousAt
      have cx : ContinuousAt (fun z : ℝ×((ℝ×ℝ)×ℝ) => |-g z/z.2.2-κ|) (0,w,v) :=
        (((gc.continuousAt (x:=(0,w,v))).neg.div den xp.ne').sub continuousAt_const).abs
      have z : |-g (0,w,v)/v-κ|<η := by
        simpa only [g,Q,radialChart_zero degree jm even b σ side,κ,sub_self,abs_zero] using ep
      exact (cx.eventually_lt continuousAt_const z).mono (fun _ h => Or.inl h)
    · have nonzero : crest m P.leadingCoeff x≠0 := fun eqv => eq (strict.injOn (D.beyond.le.trans hx.1)
        (D.beyond.trans hv.1).le (eqv.trans vz.symm))
      have localVal : A*(0:ℝ)^m < |f (0,w,x)| := by
        simpa only [f,Q,radialChart_zero degree jm even b σ side,crestPolynomial_eval,zero_pow (by omega : m≠0),mul_zero] using abs_pos.mpr nonzero
      have small : Continuous (fun z : ℝ×((ℝ×ℝ)×ℝ) => A*z.1^m) := by fun_prop
      exact (small.continuousAt.eventually_lt fc.abs.continuousAt localVal).mono (fun _ h => Or.inr h)
  filter_upwards [tendsto_inv_atTop_zero.eventually all] with R good
  intro w hw x hx F val
  exact (good (w,x) ⟨hw,hx⟩).resolve_right ((by simpa only [inv_pow,div_eq_mul_inv] using val : |F.eval x|≤A*(R⁻¹)^m).not_gt)

end ClassicalLienard.Cap
