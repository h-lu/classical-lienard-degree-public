module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestSkew

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Upper hit obtained by reversing the true shot from the common
prescribed lower axis ordinate -H in the normalized exterior field. -/
def referenceHeight (P : ℝ[X]) (m j : ℕ) (b R H σ : ℝ) (w : ℝ×ℝ) : ℝ :=
  -lowerHit (field (-(chart P m j b R⁻¹ w)) ((R/R^m)^2)) σ H

/-- The contributions of the entire common even profile cancel when
bounding the difference of its two perturbed maximum values. -/
theorem peak_difference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (jo : Odd j) (jp : 0<j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (M : ℝ) {H : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H)
    {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let Q := fun σ => radialChart P m j (P.coeff j) σ R⁻¹ w
      ∀ (A : RegularCrest (Q 1) D.left D.cut) (B : RegularCrest (Q (-1)) D.left D.cut),
      |R^(m-j)*((Q 1).eval A.radius-(Q (-1)).eval B.radius)-2*w.2|<η := by
  filter_upwards [oddJet_at_maxima degree two jm even jo jp cp nz high M 1 (.inl rfl) D (half_pos ep),
    oddJet_at_maxima degree two jm even jo jp cp nz high M (-1) (.inr rfl) D (half_pos ep),
    eventually_gt_atTop (0:ℝ)] with R pos neg rp
  intro w hw Q A B
  have top (x : ℝ) : R^(m-j)*((Q 1).eval x-(Q (-1)).eval x)=2*oddJet P j (P.coeff j) R⁻¹ w x := by
    simpa only [Q,radialChart_eval,one_mul,neg_one_mul] using chart_difference degree jm even jo jp nz high rp w x
  have dc := (D.interval.trans D.separated).trans D.finite
  have a := A.maximum B.radius ⟨B.pos.le,(B.before.trans dc).le⟩
  have b := B.maximum A.radius ⟨A.pos.le,(A.before.trans dc).le⟩
  have low := mul_le_mul_of_nonneg_left (sub_le_sub_right a ((Q (-1)).eval B.radius)) (pow_pos rp (m-j)).le
  have upper := mul_le_mul_of_nonneg_left (sub_le_sub_left b ((Q 1).eval A.radius)) (pow_pos rp (m-j)).le
  rw [top] at low upper
  exact abs_lt.mpr ⟨by linarith only [low,(abs_lt.mp (neg w hw B)).1], by linarith only [upper,(abs_lt.mp (pos w hw A)).2]⟩

/-- The first matching residual is evaluated on actual physical
reference heights. Uniformity covers every bounded pair of controls
and both degree gaps, including the common even perturbation of order
R⁻² that is larger than the odd perturbation for gap three. -/
theorem reference_difference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (jo : Odd j) (jp : 1<j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (M : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      |R^(m-j)*(referenceHeight P m j (P.coeff j) R H 1 w-
        referenceHeight P m j (P.coeff j) R H (-1) w)-2*w.2|<η := by
  let b := P.coeff j
  have slow : Tendsto (fun R : ℝ => D.cut/R^(j-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [peak_difference degree two jm even jo (by omega) cp nz high M D (half_pos ep),
    regular_chart_crest degree two jm even cp b M 1 (.inl rfl) D,
    regular_chart_crest degree two jm even cp b M (-1) (.inr rfl) D,
    chart_marks degree two jm even zero focus b M 0 hp D,slow.eventually_lt_const (half_pos ep),
    eventually_gt_atTop (0:ℝ)] with R compare getA getB marks tiny rp
  intro w hw
  let Q := fun σ => radialChart P m j b σ R⁻¹ w
  let A := (getA w hw).some
  let B := (getB w hw).some
  let h := fun σ => referenceHeight P m j b R H σ w
  let scale := R^(m-j)
  have denom : R^m=scale*(R^(j-1)*R) := by dsimp only [scale]; rw [← pow_succ,← pow_add]; congr 1; omega
  have factor : scale*(Real.sqrt ((R/R^m)^2)*D.cut)=D.cut/R^(j-1) := by
    rw [Real.sqrt_sq (div_pos rp (pow_pos rp m)).le,denom]
    dsimp only [scale]; field_simp
  have measured (σ : ℝ) (side : σ=1 ∨ σ= -1) (G : RegularCrest (Q σ) D.left D.cut) :
      0 ≤ scale*(h σ-(Q σ).eval G.radius) ∧ scale*(h σ-(Q σ).eval G.radius)<η/2 := by
    obtain ⟨_,_,S,_,past,stop,_⟩ := marks w hw σ side 0 (by simp)
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have f := chart_focus degree jm zero focus rp b w
    have v := at_actual_maximum S.refFlight (sq_pos_of_pos (div_pos rp (pow_pos rp m))) unit f.1
      (fun x => radialChart_eval P m j b σ R⁻¹ x w) G ((D.interval.trans D.separated).le.trans past.le) stop
    have eq : S.reference=h σ := S.reference_eq
    rw [eq] at v
    exact ⟨mul_nonneg (pow_pos rp (m-j)).le v.1,((mul_le_mul_of_nonneg_left v.2 (pow_pos rp (m-j)).le).trans_eq factor).trans_lt tiny⟩
  have a := measured 1 (.inl rfl) A
  have bnd := measured (-1) (.inr rfl) B
  have main := abs_lt.mp (compare w hw A B)
  change |scale*(h 1-h (-1))-2*w.2|<η
  change -(η/2)<scale*((Q 1).eval A.radius-(Q (-1)).eval B.radius)-2*w.2 ∧
    scale*((Q 1).eval A.radius-(Q (-1)).eval B.radius)-2*w.2<η/2 at main
  exact abs_lt.mpr ⟨by linarith only [main.1,a.1,bnd.2],by linarith only [main.2,a.2,bnd.1]⟩

end ClassicalLienard.Cap
