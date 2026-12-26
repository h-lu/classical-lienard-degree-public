module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialDepth

@[expose] public section

/-! The negative-height part of Lemma 3.2 in the original classical
coordinates and at the manuscript's preparation scale. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory Hilbert16Target
open scoped Topology

theorem PhysicalIncomingMark.dilate {P : ℝ[X]} {σ h b A : ℝ} (mark : PhysicalIncomingMark P σ h b)
    (ap : 0<A) : PhysicalIncomingMark (rescaled P A A) σ (A*h) (A*b) := by
  obtain ⟨T,tp,γ,ode,hit,mono,escape,height⟩ := mark
  refine ⟨T,tp,fun t => scaleState A A (γ t),?_,by simp [hit],?_,?_,?_⟩
  · intro t ht; have der := ode t ht; apply hasDerivWithinAt_pi.mpr
    intro i; fin_cases i
    · convert! (hasDerivWithinAt_pi.mp der 0).const_mul A using 1
      simp [scaleState,ap.ne']; ring
    · convert! (hasDerivWithinAt_pi.mp der 1).const_mul A using 1
      simp [scaleState]; ring
  · intro t ht u hu lt
    simpa only [scaleState,Matrix.cons_val_zero,mul_left_comm] using mul_lt_mul_of_pos_left (mono ht hu lt) ap
  · simpa only [scaleState,Matrix.cons_val_zero,mul_left_comm] using
      (tendsto_const_mul_atTop_of_pos ap).mpr escape
  · exact height.const_mul A

/-- A^(2m) E(x/A) + b A^(2m-1) Q(x/A) + λ x^m. -/
def preparedPolynomial (E Q : ℝ[X]) (m : ℕ) (A b lam : ℝ) :=
  rescaled E A (A^(2*m))+rescaled Q A (b*A^(2*m-1))+C lam*X^m

private theorem prepare_scale {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m) {A b : ℝ} (ap : 0<A) (bp : 0<b) (lam : ℝ) :
    let t := b/A
    let v := A/(A^m)^2
    let u := lam/(A^m*t^2)
    rescaled (depthTestPolynomial E Q (X^m) t v u) A A=preparedPolynomial E Q m A b lam := by
  dsimp only
  apply Polynomial.funext
  intro x
  have full : A^(2*m)=(A^m)^2 := pow_mul' A 2 m
  have pred : A^(2*m-1)*A=(A^m)^2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega),full]
  have dec : A^(2*m-1)=(A^m)^2/A := (eq_div_iff ap.ne').mpr pred
  simp only [preparedPolynomial,eval_add,eval_rescaled,depthTestPolynomial,eval_mul,eval_C,eval_pow,eval_X,full,dec,div_pow]
  field_simp

/-- All finite nonzero signed depth tests hold on actual rays of the
prepared classical polynomial for all sufficiently large A. This holds
throughout the full bounded λ interval, including any tail balance there. -/
theorem prepared_negative_depth_signs {E Q : ℝ[X]} {d m k : ℕ} {c b B : ℝ}
    (hm : 2 ≤ m) (odd : Odd m) (md : m<d) (bp : 0<b) (bn : 0≤B)
    (cp : 0<c) (ep : ∀ r≥0, 0≤E.eval r) (tail : ∀ r≥1, c*r^d≤E.eval r)
    (dq : Q.natDegree<d) (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r)
    (ed : X^2∣E) (qd : X^2∣Q) (H : Fin k → ℝ) (hp : ∀ i, 0<H i)
    (nz : ∀ i, depthIntegral E.eval Q.eval (H i)≠0) :
    ∀ᶠ A : ℝ in atTop, ∀ lam : ℝ, |lam|≤B → ∀ i,
      let P := preparedPolynomial E Q m A b lam
      let h := -(A^(2*m)*H i)
      ∃ y z : ℝ, PhysicalIncomingMark P 1 h y ∧ PhysicalIncomingMark P (-1) h z ∧
        0<depthIntegral E.eval Q.eval (H i)*(y-z) := by
  have each (i : Fin k) : ∀ᶠ A : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial E Q m A b lam
      let h := -(A^(2*m)*H i)
      ∃ y z : ℝ, PhysicalIncomingMark P 1 h y ∧ PhysicalIncomingMark P (-1) h z ∧
        0<depthIntegral E.eval Q.eval (H i)*(y-z) := by
    obtain ⟨T,tp,sgn⟩ := classical_negative_depth_sign (by omega : 2<d) (hp i)
      (div_nonneg bn (sq_nonneg b)) cp ep tail dq (show (X^m : ℝ[X]).natDegree<d by simpa using md)
      ee oq (fun r => by simp only [eval_pow,eval_X,odd.neg_pow]) ed qd (pow_dvd_pow X hm) (nz i)
    have small := (tendsto_inv_atTop_zero.const_mul b).eventually_lt_const (by simpa using tp)
    filter_upwards [small,eventually_ge_atTop (1:ℝ),eventually_ge_atTop b⁻¹] with A tiny one high
    have ap := zero_lt_one.trans_le one
    let t := b/A
    let v := A/(A^m)^2
    have tt : 0<t := div_pos bp ap
    have vp : 0<v := by dsimp only [v]; positivity
    have tT : t<T := by simpa only [t,div_eq_mul_inv] using tiny
    have ab : 1≤A*b := (inv_le_iff_one_le_mul₀ bp).mp high
    have aM : A^2≤A^m := pow_le_pow_right₀ one hm
    have large : A^3≤(A^m)^2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one (by omega)
    have vt : v≤t := by
      change A/(A^m)^2≤b/A
      rw [div_le_div_iff₀ (sq_pos_of_pos (pow_pos ap _)) ap]
      nlinarith only [mul_le_mul_of_nonneg_right ab (sq_nonneg A),mul_le_mul_of_nonneg_left large bp.le]
    intro lam lamBound
    let u := lam/(A^m*t^2)
    have ub : |u|≤B/b^2 := by
      have lt : 0<A^m*t^2 := by positivity
      have den : b^2≤A^m*t^2 := by
        dsimp only [t]; rw [div_pow,mul_div_assoc',le_div_iff₀ (sq_pos_of_pos ap)]
        linarith only [mul_le_mul_of_nonneg_right aM (sq_nonneg b)]
      dsimp only [u]; rw [abs_div,abs_of_pos lt]; exact div_le_div₀ bn lamBound (sq_pos_of_pos bp) den
    obtain ⟨y,z,Y,Z,good⟩ := sgn t ⟨tt,tT⟩ v ⟨vp,vt⟩ u ub
    have eq : rescaled (depthTestPolynomial E Q (X^m) t v u) A A=preparedPolynomial E Q m A b lam :=
      prepare_scale hm ap bp lam
    have height : A*(-H i/v)= -(A^(2*m)*H i) := by rw [pow_mul' A 2 m]; dsimp only [v]; field_simp
    have Y' := Y.dilate ap; have Z' := Z.dilate ap
    rw [eq,height] at Y' Z'
    exact ⟨A*y,A*z,Y',Z',by linarith only [mul_pos ap good]⟩
  filter_upwards [eventually_all.mpr each] with A tests
  exact fun lam bnd i => tests i lam bnd

end SparseLienard
