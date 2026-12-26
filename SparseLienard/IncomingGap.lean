module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedAction
public import SparseLienard.RisingTail

public section

/-! Finite strength bounds for the distance of an incoming physical hit
from the ordinary limit. Ordering the actual graphs orders their derivative
densities. A common high cutoff then bounds all tested heights at once. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology

/-- Raising the terminal height decreases the derivative of the axis intercept. -/
theorem IncomingFamily.deriv_intercept_antitone {q : ℝ → ℝ} {ε c d K : ℝ}
    (F : IncomingFamily q ε) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε)
    (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d≤q x) : Antitone (deriv F.intercept) := by
  intro h k hk
  rcases hk.eq_or_lt with rfl|lt
  · rfl
  rw [(F.intercept_hasDerivAt qc he hc hd tail h).deriv,
    (F.intercept_hasDerivAt qc he hc hd tail k).deriv]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have integ (a : ℝ) : IntegrableOn (fun x => ε*x/(q x-F.curve a x)^2) (Ioi 0) := by
    simp only [pow_two]
    exact (F.solves a).transportDensity_integrable (F.solves a) qc he hc hd tail
  apply setIntegral_mono_on (integ h) (integ k) measurableSet_Ioi
  intro x hx
  have xp : 0<x := hx
  have order := (F.solves h).strict_order qc (F.solves k) lt xp.le
  have pos := sub_pos.mpr ((F.solves k).graph.below x xp.le)
  apply div_le_div_of_nonneg_left (mul_nonneg he xp.le) (sq_pos_of_pos pos)
  exact pow_le_pow_left₀ pos.le (sub_le_sub_left order.le _) _

/-- An increment is bounded by the length times the derivative at either endpoint. -/
theorem IncomingFamily.intercept_increment_bounds {q : ℝ → ℝ} {ε c d K h k : ℝ}
    (F : IncomingFamily q ε) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε)
    (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d≤q x) (hk : h≤k) :
    (k-h)*deriv F.intercept k ≤ F.intercept k-F.intercept h ∧
      F.intercept k-F.intercept h ≤ (k-h)*deriv F.intercept h := by
  rcases hk.eq_or_lt with rfl|lt
  · simp
  have diff (x : ℝ) := (F.intercept_hasDerivAt qc he hc hd tail x).differentiableAt
  obtain ⟨u,hu,eq⟩ := exists_deriv_eq_slope F.intercept lt (F.lipschitz he qc).continuous.continuousOn
    (fun x _ => (diff x).differentiableWithinAt)
  have identity := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq
  rw [← identity,mul_comm (deriv F.intercept u)]
  exact ⟨mul_le_mul_of_nonneg_left (F.deriv_intercept_antitone qc he hc hd tail hu.2.le) (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left (F.deriv_intercept_antitone qc he hc hd tail hu.1.le) (sub_nonneg.mpr lt.le)⟩

/-- One cutoff works for every lower test height and every positive test
window below it. Both bounds concern the actual distance to the ordinary
limiting hit. The upper remainder is exponentially small in the strength. -/
theorem exterior_incoming_gap_at_small_strength {P : ℝ[X]} {σ c d K κ a s R : ℝ}
    (divisible : X^2∣P) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (kp : 0<κ) (ha : 0≤a)
    (as' : a<s) (sr : s<R) (rise : ∀ x ∈ Ioo a R, κ*x≤σ*P.derivative.eval (σ*x))
    (bottom : ∀ x≥R, P.eval (σ*R)≤P.eval (σ*x)) (test : ℝ) :
    ∃ H>test, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (F : IncomingFamily (fun x => P.eval (σ*x)) ε)
      (h δ : ℝ), 0<δ → h+δ≤H →
      δ*deriv F.intercept (h+δ) ≤ ordinaryLimit P ε σ-F.intercept h ∧
      ordinaryLimit P ε σ-F.intercept h ≤ (H-h)*deriv F.intercept h+
        2*ε/κ*Real.exp (-(κ^2*(s^2-a^2)/(8*ε))) := by
  obtain ⟨_,_,H,high,cuts⟩ := exterior_cutoffs_at_small_strength divisible unit hc hd tail kp ha as' sr rise bottom test
  refine ⟨H,high,?_⟩
  have qc : ContinuousOn (fun x : ℝ => P.eval (σ*x)) (Ici 0) := (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  filter_upwards [cuts,self_mem_nhdsWithin] with ε data positive
  have he : 0<ε := positive
  obtain ⟨b,y,_,Y,bl,_,err⟩ := data
  intro F h δ dp room
  have atCut : F.intercept H=y 0 := (F.solves H).unique he.le qc Y (le_refl (0:ℝ))
  have below : F.intercept (h+δ)<ordinaryLimit P ε σ :=
    (F.solves (h+δ)).intercept_lt_ordinary divisible he unit hc hd tail
  have near := (F.intercept_increment_bounds qc he.le hc hd tail (show h≤h+δ by linarith)).1
  have far := (F.intercept_increment_bounds qc he.le hc hd tail (show h≤H by linarith)).2
  rw [add_sub_cancel_left] at near
  rw [← atCut] at err
  exact ⟨by linarith only [near,below],by linarith only [far,bl,err]⟩

/-- A finite-strength exterior action comparison for the actual incoming
distance. The radial weight, high cutoff and physical incoming family are
all constructed. The lower exponent uses the action at the tested height. -/
theorem exterior_incoming_gap_capped_action {P : ℝ[X]} {σ c d K κ a s R : ℝ}
    (divisible : X^2∣P) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (kp : 0<κ) (ha : 0≤a)
    (as' : a<s) (sr : s<R) (rise : ∀ x ∈ Ioo a R, κ*x≤σ*P.derivative.eval (σ*x))
    (bottom : ∀ x≥R, P.eval (σ*R)≤P.eval (σ*x)) (test : ℝ) :
    let q := fun x => P.eval (σ*x)
    ∃ g : ℝ[X], (∀ x : ℝ, x*g.eval x=σ*P.derivative.eval (σ*x)) ∧
      ∃ H>test, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ F : IncomingFamily q ε,
        ∀ A h δ : ℝ, K≤A → 0<A → 2*H≤c*A^d → 0<δ → h+δ≤H →
        let I := cappedInwardAction q g h A
        let E := fun u => cappedActionError q (F.curve u) g ε c d A
        let V := |g.eval A|+|g.eval 0|+(∫ x in (0:ℝ)..A, |g.derivative.eval x|)
        δ*Real.exp (-(I+δ*V+E (h+δ))/ε) ≤ ordinaryLimit P ε σ-F.intercept h ∧
        ordinaryLimit P ε σ-F.intercept h ≤ (H-h)*Real.exp ((E h-I)/ε)+
          2*ε/κ*Real.exp (-(κ^2*(s^2-a^2)/(8*ε))) := by
  let q := fun x => P.eval (σ*x)
  obtain ⟨g,slope⟩ := exists_radial_slope divisible σ
  have pc : ContDiff ℝ 1 P.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)
  have smooth : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  have dq (x : ℝ) : HasDerivAt q (x*g.eval x) x := by
    rw [slope]
    convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1
    simp; ring
  obtain ⟨H,high,cuts⟩ := exterior_incoming_gap_at_small_strength divisible unit hc hd tail kp ha as' sr rise bottom test
  refine ⟨g,slope,H,high,?_⟩
  filter_upwards [cuts,self_mem_nhdsWithin] with ε bounds positive
  have he : 0<ε := positive
  let F := polynomialIncomingFamily divisible he unit hc hd tail
  refine ⟨F,?_⟩
  intro A h δ ka ap tall dp room
  have hH : h≤H := by linarith
  have hit := bounds F h δ dp room
  have left := (F.deriv_capped_bounds g smooth dq he hc hd tail ka ap room tall).1
  have right := (F.deriv_capped_bounds g smooth dq he hc hd tail ka ap hH tall).2
  have var := cappedInwardAction_height_lipschitz g smooth ap.le (h+δ) h
  rw [show h-(h+δ) = -δ by ring,abs_neg,abs_of_pos dp] at var
  have shift := (abs_le.mp var).2
  constructor
  · apply le_trans _ hit.1
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply le_trans _ left
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [shift]
  · exact hit.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hH)) _)

end SparseLienard
