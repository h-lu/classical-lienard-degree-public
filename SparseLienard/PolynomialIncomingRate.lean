module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UniformIncomingRate
public import SparseLienard.PolynomialRateBounds

@[expose] public section

/-! The two physical incoming rates for an even leading polynomial and
bounded odd lower-degree perturbations. Tail and compact bounds are
constructed from the polynomials. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

/-- The same radius lies past the entire test window for the full coefficient square. -/
def AboveHeightCut (E Q R : ℝ[X]) (test A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → ∀ x≥A, test < perturbedProfile E Q R z x

theorem perturbed_quadratic_ceiling {E Q R : ℝ[X]} (e2 : X^2∣E) (q2 : X^2∣Q) (r2 : X^2∣R) :
    ∃ M>0, ∀ z : ℝ × ℝ, |z.1|≤1 → |z.2|≤1 → ∀ x∈Icc (0:ℝ) 1,
      perturbedProfile E Q R z x≤M*x^2 := by
  obtain ⟨U,rfl⟩ := e2; obtain ⟨B,rfl⟩ := q2; obtain ⟨C,rfl⟩ := r2
  refine ⟨familyBound U B C 1+1,by linarith [familyBound_nonneg U B C 1],?_⟩
  intro z s t x hx
  have up := (le_abs_self _).trans (perturbedProfile_bound U B C s t (show |x|≤1 by simpa only [abs_of_nonneg hx.1] using hx.2))
  have eq : perturbedProfile (X^2*U) (X^2*B) (X^2*C) z x=x^2*perturbedProfile U B C z x := by
    simp [perturbedProfile]; ring
  rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left up (sq_nonneg x),sq_nonneg x]

/-- Reflection and the radial differentiation identities for the same
coefficient square used by both exterior estimates. -/
theorem perturbed_side_data {E Q R g k w : ℝ[X]} (z : ℝ × ℝ) (σ : ℝ) (unit : σ=1 ∨ σ= -1)
    (e2 : X^2∣E) (q2 : X^2∣Q) (r2 : X^2∣R)
    (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x) (orr : ∀ x, R.eval (-x)= -R.eval x)
    (gd : ∀ x, x*g.eval x=E.derivative.eval x) (kd : ∀ x, x*k.eval x=Q.derivative.eval x)
    (wd : ∀ x, x*w.eval x=R.derivative.eval x) :
    let u := (σ*z.1,σ*z.2)
    let P := perturbedPolynomial E Q R z
    (fun x => P.eval (σ*x))=perturbedProfile E Q R u ∧
      (∀ x, σ*P.derivative.eval (σ*x)=perturbedProfile E.derivative Q.derivative R.derivative u x) ∧
      (∀ x, x*(perturbedPolynomial g k w u).eval x=σ*P.derivative.eval (σ*x)) ∧ X^2∣P := by
  let u := (σ*z.1,σ*z.2)
  let P := perturbedPolynomial E Q R z
  have parity : (fun x => P.eval (σ*x))=perturbedProfile E Q R u := by
    funext x; rcases unit with rfl|rfl <;> simp [P,u,perturbedProfile,ee,oq,orr]
  have der (x : ℝ) : σ*P.derivative.eval (σ*x)=perturbedProfile E.derivative Q.derivative R.derivative u x := by
    have side : HasDerivAt (fun r : ℝ => P.eval (σ*r)) (σ*P.derivative.eval (σ*x)) x := by
      convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; simp; ring
    rw [parity] at side
    have alt := (perturbedPolynomial E Q R u).hasDerivAt x
    simpa only [perturbedPolynomial_derivative,perturbedPolynomial_eval] using
      side.unique (show HasDerivAt (perturbedProfile E Q R u) ((perturbedPolynomial E Q R u).derivative.eval x) x by
        simpa only [show (perturbedPolynomial E Q R u).eval=perturbedProfile E Q R u from funext (fun r => perturbedPolynomial_eval E Q R u r)] using alt)
  have slope (x : ℝ) : x*(perturbedPolynomial g k w u).eval x=σ*P.derivative.eval (σ*x) := by
    rw [der,perturbedPolynomial_eval]; dsimp only [perturbedProfile]
    rw [← gd,← kd,← wd]; ring
  have p2 : X^2∣P := dvd_add (dvd_add e2 (dvd_mul_of_dvd_right q2 _)) (dvd_mul_of_dvd_right r2 _)
  exact ⟨parity,der,slope,p2⟩

/-- A single radius and rate constant work on both sides and for the
entire coefficient square. No tail estimate or physical incoming family
is required as an input. The bound concerns the incoming gap of the
literal field at the stated restoring strength. -/
theorem polynomial_incoming_log_rate {E Q R : ℝ[X]} {test : ℝ} (hp : 0≤test)
    (e2 : X^2∣E) (q2 : X^2∣Q) (r2 : X^2∣R) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree)
    (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x) (orr : ∀ x, R.eval (-x)= -R.eval x) :
    ∃ (g k w : ℝ[X]), (∀ x, x*g.eval x=E.derivative.eval x) ∧ (∀ x, x*k.eval x=Q.derivative.eval x) ∧
      (∀ x, x*w.eval x=R.derivative.eval x) ∧ ∃ A>0, AboveHeightCut E Q R test A ∧ ∃ C>0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ z : ℝ × ℝ, |z.1|≤1 → |z.2|≤1 → ∀ σ : ℝ, σ=1 ∨ σ= -1 →
          let P := perturbedPolynomial E Q R z
          let u := (σ*z.1,σ*z.2)
          ∃ F : IncomingFamily (fun x => P.eval (σ*x)) ε, ∀ h∈Icc 0 test,
            |-ε*Real.log (ordinaryLimit P ε σ-F.intercept h)-cappedInwardAction
              (perturbedProfile E Q R u) (perturbedPolynomial g k w u) h A|≤C*exteriorRateError ε := by
  obtain ⟨g,gd⟩ := exists_radial_slope e2 1
  obtain ⟨k,kd⟩ := exists_radial_slope q2 1
  obtain ⟨w,wd⟩ := exists_radial_slope r2 1
  simp only [one_mul] at gd kd wd
  obtain ⟨M,mp,cone⟩ := perturbed_quadratic_ceiling e2 q2 r2
  obtain ⟨K,k1,tails⟩ := perturbed_rising_tail lp dp dq dr
  let κ := E.derivative.leadingCoeff/4
  have kp : 0<κ := by dsimp [κ]; rw [leadingCoeff_derivative]; positivity [show 0<E.natDegree by omega]
  let B := familyBound E Q R
  let V := fun A => 2*familyBound g k w A+A*familyBound g.derivative k.derivative w.derivative A
  have vn (A : ℝ) (ap : 0≤A) : 0≤V A :=
    add_nonneg (mul_nonneg (by norm_num) (familyBound_nonneg ..)) (mul_nonneg ap (familyBound_nonneg ..))
  obtain ⟨A,ap,ka,high,C,cp,rate⟩ := uniform_incoming_log_rate (K := K) (div_pos lp (by norm_num : (0:ℝ)<4))
    (show (2:ℝ)<E.natDegree by exact_mod_cast dp) kp mp hp B V (fun x _ => familyBound_nonneg ..) vn
  have cut : AboveHeightCut E Q R test A := by
    refine ⟨k1.trans ka,?_⟩
    intro z s t x hx
    have grow := Real.rpow_le_rpow ap.le hx (Nat.cast_nonneg E.natDegree)
    have coef := div_pos lp (by norm_num : (0:ℝ)<4)
    exact lt_of_lt_of_le (by linarith only [hp,high,mul_le_mul_of_nonneg_left grow coef.le]) (tails x (ka.trans hx) z s t).1
  refine ⟨g,k,w,gd,kd,wd,A,ap,cut,C,cp,?_⟩
  filter_upwards [rate] with ε ok
  intro z s t σ unit
  let u := (σ*z.1,σ*z.2)
  let P := perturbedPolynomial E Q R z
  have u1 : |u.1|≤1 := by rcases unit with rfl|rfl <;> simpa [u] using s
  have u2 : |u.2|≤1 := by rcases unit with rfl|rfl <;> simpa [u] using t
  obtain ⟨parity,der,slope,p2⟩ := perturbed_side_data z σ unit e2 q2 r2 ee oq orr gd kd wd
  change (fun x => P.eval (σ*x))=perturbedProfile E Q R u at parity
  have result := ok P (perturbedPolynomial g k w u) σ p2 (by rcases unit with rfl|rfl <;> norm_num)
    slope (fun x hx => (congrFun parity x).symm ▸ (tails x hx u u1 u2).1) (fun x hx => (der x).symm ▸ (tails x hx u u1 u2).2)
    (fun A _ x hx => (congrFun parity x).symm ▸ perturbedProfile_bound E Q R u1 u2
      (show |x|≤A by simpa only [abs_of_nonneg hx.1] using hx.2))
    (fun A hA => perturbed_slope_variation g k w u1 u2 hA)
    (fun x hx => (congrFun parity x).symm ▸ cone u u1 u2 x hx)
  obtain ⟨F,T⟩ := result
  exact ⟨F,fun h hh => by simpa only [parity] using T h hh⟩

end SparseLienard
