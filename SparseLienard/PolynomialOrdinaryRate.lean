module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UniformOrdinaryRate
public import SparseLienard.PolynomialIncomingRate

public section

/-! Ordinary exterior rates for the same moving polynomial family as
the incoming rates. Compact slope bounds and the axis ceiling are
computed from coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem polynomial_ordinary_log_rate {E Q R : ℝ[X]} {test : ℝ} (hn : 0≤test)
    (e2 : X^2∣E) (q2 : X^2∣Q) (r2 : X^2∣R) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree)
    (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x) (orr : ∀ x, R.eval (-x)= -R.eval x)
    {g k w : ℝ[X]} (gd : ∀ x, x*g.eval x=E.derivative.eval x) (kd : ∀ x, x*k.eval x=Q.derivative.eval x)
    (wd : ∀ x, x*w.eval x=R.derivative.eval x) :
    ∃ C>0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : ℝ × ℝ, |z.1|≤1 → |z.2|≤1 →
      ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ h∈Ioc 0 test,
      let P := perturbedPolynomial E Q R z
      let u := (σ*z.1,σ*z.2)
      let I := turnInwardAction (perturbedProfile E Q R u) (perturbedPolynomial g k w u)
      let F := turnPotential P ε σ h
      ∃ m≥F, (∀ v≥F, I m≤I v) ∧
        |-ε*Real.log (lowerHit (field P ε) σ h-ordinaryLimit P ε σ)-I m|≤C*exteriorRateError ε := by
  obtain ⟨M,mp,cone⟩ := perturbed_quadratic_ceiling e2 q2 r2
  obtain ⟨K,_,tails⟩ := perturbed_rising_tail lp dp dq dr
  let V := fun A => 3*familyBound g k w A+A*familyBound g.derivative k.derivative w.derivative A
  have vn (A : ℝ) (an : 0≤A) : 0≤V A :=
    add_nonneg (mul_nonneg (by norm_num) (familyBound_nonneg ..)) (mul_nonneg an (familyBound_nonneg ..))
  have kp : 0<E.derivative.leadingCoeff/4 := by rw [leadingCoeff_derivative]; positivity [show 0<E.natDegree by omega]
  obtain ⟨C,cp,rate⟩ := uniform_ordinary_log_rate (K := K) (div_pos lp (by norm_num : (0:ℝ)<4))
    (show (2:ℝ)<E.natDegree by exact_mod_cast dp) kp mp hn (familyBound E Q R) V (fun _ _ => familyBound_nonneg ..) vn
  refine ⟨C,cp,?_⟩
  filter_upwards [rate] with ε valid
  intro z t1 t2 σ side h hh
  let P := perturbedPolynomial E Q R z
  let u := (σ*z.1,σ*z.2)
  let G := perturbedPolynomial g k w u
  have u1 : |u.1|≤1 := by rcases side with rfl|rfl <;> simpa [u] using t1
  have u2 : |u.2|≤1 := by rcases side with rfl|rfl <;> simpa [u] using t2
  obtain ⟨parity,der,slope,p2⟩ := perturbed_side_data z σ side e2 q2 r2 ee oq orr gd kd wd
  change (fun x => P.eval (σ*x))=perturbedProfile E Q R u at parity
  have var (A : ℝ) (ap : 0≤A) (x : ℝ) (hx : x∈Icc 0 A) : slopeVariation G x ≤ V A := by
    have sup : |G.eval x|≤familyBound g k w A := by
      rw [perturbedPolynomial_eval]; exact perturbedProfile_bound g k w u1 u2 (by simpa only [abs_of_nonneg hx.1] using hx.2)
    have ctrl := perturbed_slope_variation g k w u1 u2 ap
    change slopeVariation G A≤_ at ctrl
    have cmp := intervalIntegral.integral_mono_interval (μ := volume) (le_refl (0:ℝ)) hx.1 hx.2
      (Eventually.of_forall fun r => abs_nonneg (G.derivative.eval r)) (G.derivative.continuous.abs.intervalIntegrable 0 A)
    dsimp only [V,slopeVariation] at ctrl ⊢
    linarith only [sup,ctrl,cmp,abs_nonneg (G.eval A)]
  have actual := valid P G σ p2 (by rcases side with rfl|rfl <;> norm_num) slope
    (fun x hx => (congrFun parity x).symm ▸ (tails x hx u u1 u2).1) (fun x hx => (der x).symm ▸ (tails x hx u u1 u2).2)
    (fun A _ x hx => (congrFun parity x).symm ▸ perturbedProfile_bound E Q R u1 u2 (by simpa only [abs_of_nonneg hx.1] using hx.2))
    var (fun x hx => (congrFun parity x).symm ▸ cone u u1 u2 x hx) h hh
  simpa only [parity] using actual

end SparseLienard
