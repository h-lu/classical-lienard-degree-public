module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.HalfReturn

@[expose] public section

/-! Positive diagonal coordinate changes and the associated physical clock. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target

def rescaled (P : ℝ[X]) (A B : ℝ) := Polynomial.C B * P.comp (Polynomial.C A⁻¹ * X)

@[simp] theorem eval_rescaled (P : ℝ[X]) (A B x : ℝ) :
    (rescaled P A B).eval x = B * P.eval (x/A) := by
  simp only [rescaled,eval_C_mul,eval_comp,eval_X,div_eq_mul_inv]
  rw [mul_comm A⁻¹ x]

theorem coeff_rescaled (P : ℝ[X]) (A B : ℝ) (k : ℕ) :
    (rescaled P A B).coeff k = B * (P.coeff k * A⁻¹^k) := by
  rw [rescaled,coeff_C_mul]
  congr 1
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial n c =>
    rw [monomial_comp,mul_pow,← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial]
    simp only [coeff_monomial_apply]
    split_ifs with e
    · subst k; rfl
    · simp

theorem support_rescaled (P : ℝ[X]) {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) :
    (rescaled P A B).support = P.support := by
  ext k
  simp [mem_support_iff,coeff_rescaled,ha,hb]

def scaleState (A B : ℝ) (z : Plane) : Plane := ![A*z 0,B*z 1]

theorem scaled_velocity {P : ℝ[X]} {ε A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {γ : ℝ → Plane} {t : ℝ}
    (ode : HasDerivAt γ (fieldValue (field P ε) (γ ((B/A)*t))) ((B/A)*t)) :
    let η := fun s => scaleState A B (γ ((B/A)*s))
    HasDerivAt η (fieldValue (field (rescaled P A B) (ε*(B/A)^2)) (η t)) t := by
  dsimp only
  apply hasDerivAt_pi.mpr
  intro i
  have clock := (hasDerivAt_id t).const_mul (B/A)
  fin_cases i
  · convert! (((hasDerivAt_pi.mp ode 0).comp t clock).const_mul A) using 1
    simp [scaleState, hA.ne']
    field_simp
  · convert! (((hasDerivAt_pi.mp ode 1).comp t clock).const_mul B) using 1
    simp [scaleState]
    field_simp

theorem scaled_periodicSolution {P : ℝ[X]} {ε A B T : ℝ} (hA : 0 < A) (hB : 0 < B)
    {γ : ℝ → Plane} (per : PeriodicSolution (field P ε) γ T) :
    PeriodicSolution (field (rescaled P A B) (ε*(B/A)^2))
      (fun t => scaleState A B (γ ((B/A)*t))) (T/(B/A)) := by
  have c := div_pos hB hA
  obtain ⟨s,t,ne⟩ := per.2.2.2
  refine ⟨div_pos per.1 c,?_,fun t => scaled_velocity hA hB (per.2.2.1 _),
    s/(B/A),t/(B/A),?_⟩
  · intro t
    simp only [mul_add, mul_div_cancel₀ _ c.ne']
    exact congrArg (scaleState A B) (per.2.1 _)
  · simp only [mul_div_cancel₀ _ c.ne']
    intro e
    apply ne
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hA.ne' (congrFun e 0)
    · exact mul_left_cancel₀ hB.ne' (congrFun e 1)

@[simp] theorem scaleState_axis (A B y : ℝ) : scaleState A B (axis y) = axis (B*y) := by
  ext i; fin_cases i <;> simp [scaleState]

/-- A positive diagonal change transports the complete first half-flight,
including its time, strict side and both section hits. -/
def HalfFlight.rescale {P : ℝ[X]} {ε σ h b A B : ℝ} (H : HalfFlight (field P ε) σ h b)
    (hA : 0 < A) (hB : 0 < B) :
    HalfFlight (field (rescaled P A B) (ε*(B/A)^2)) σ (B*h) (B*b) := by
  let c := B/A
  have pos : 0 < c := div_pos hB hA
  let T := H.time/c
  have last : c*T = H.time := mul_div_cancel₀ _ pos.ne'
  have into (s : ℝ) (hs : s ∈ Icc 0 T) : c*s ∈ Icc 0 H.time :=
    ⟨mul_nonneg pos.le hs.1,(mul_le_mul_of_nonneg_left hs.2 pos.le).trans_eq last⟩
  refine ⟨T,(fun t => scaleState A B (H.path (c*t))),div_pos H.time_pos pos,mul_pos hB H.upper_pos,
    mul_neg_of_pos_of_neg hB H.lower_neg,?_,?_,?_,?_⟩
  · simp [H.start]
  · simp [last,H.finish]
  · intro t ht
    have d := (H.solves _ (into t ht)).scomp t ((hasDerivAt_id t).const_mul c).hasDerivWithinAt into
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · convert! (hasDerivWithinAt_pi.mp d 0).const_mul A using 1
      simp [scaleState,c]
      field_simp
    · convert! (hasDerivWithinAt_pi.mp d 1).const_mul B using 1
      simp [scaleState,c]
      field_simp
  · intro t ht
    have s := H.side _ (show c*t ∈ Ioo 0 H.time from
      ⟨mul_pos pos ht.1,(mul_lt_mul_of_pos_left ht.2 pos).trans_eq last⟩)
    change 0 < σ*(A*H.path (c*t) 0)
    rwa [mul_left_comm,mul_pos_iff_of_pos_left hA]

end SparseLienard
