module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Coefficients
public import SparseLienard.RelativeUpperDeficit

@[expose] public section

/-! The exterior polynomial of Proposition 3.3 and the relation between
squared upper ordinates and the paper's ordinary ordinate gaps. -/
noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- The expansion in physical x of equation (3.6), with an arbitrary
input polynomial P. The two odd controls are shared by every launch. -/
def exterior (P : ℝ[X]) (m j : ℕ) (c b R lam θ : ℝ) : ℝ[X] :=
  P + monomial (j+2) ((lam+θ-b)/R^2) + monomial (j+4) (-lam/R^4)
    + monomial (m+2) (-c*(m:ℝ)/((m:ℝ)+2)/R^2)

@[simp] theorem exterior_zero (P : ℝ[X]) (m j : ℕ) (c b R lam θ : ℝ) :
    (exterior P m j c b R lam θ).eval 0 = P.eval 0 := by
  simp [exterior,eval_monomial]

theorem exterior_eval_scaled (P : ℝ[X]) (m j : ℕ) (c b lam θ x : ℝ) {R : ℝ} (pos : 0 < R) :
    (exterior P m j c b R lam θ).eval x =
      R^m * (c*((x/R)^m-(m:ℝ)/((m:ℝ)+2)*(x/R)^(m+2))) +
      R^j * (b*(x/R)^j*(1-(x/R)^2) + lam*(x/R)^(j+2)*(1-(x/R)^2) + θ*(x/R)^(j+2)) +
      P.eval x - c*x^m - b*x^j := by
  simp only [exterior, eval_add, eval_monomial, div_pow, pow_add]
  field_simp [pos.ne']
  ring

theorem exterior_degree {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree = m) (hm : 6 ≤ m)
    (gap : m = j+1 ∨ m = j+3) {c b R lam θ : ℝ} (cp : 0 < c) (rp : 0 < R) (lnz : lam ≠ 0) :
    let F := exterior P m j c b R lam θ
    F.coeff (max (m+2) (j+4)) ≠ 0 ∧ F.natDegree = max (m+2) (j+4) := by
  let n := max (m+2) (j+4)
  have gt : m < n := by dsimp [n]; omega
  have topP := coeff_eq_zero_of_natDegree_lt (degree.trans_lt gt)
  have top : (exterior P m j c b R lam θ).coeff n ≠ 0 := by
    simp only [exterior, coeff_add, coeff_monomial_apply]
    rcases gap with gap | gap
    · have size : n = j+4 := by dsimp [n]; omega
      rw [size] at topP ⊢
      simp only [topP, ite_eq_right (show j+2 ≠ j+4 by omega),
        ite_eq_right (show m+2 ≠ j+4 by omega), zero_add, add_zero]
      exact div_ne_zero (neg_ne_zero.mpr lnz) (pow_ne_zero _ rp.ne')
    · have size : n = m+2 := by dsimp [n]; omega
      rw [size] at topP ⊢
      have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      simp only [topP, ite_eq_right (show j+2 ≠ m+2 by omega), ite_eq_right (show j+4 ≠ m+2 by omega),
        zero_add]
      exact div_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr cp.ne') mp.ne')
        (by positivity)) (pow_ne_zero _ rp.ne')
  refine ⟨top, le_antisymm ?_ (le_natDegree_of_ne_zero top)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro v hv
  change n < v at hv
  have high : P.natDegree < v := degree.trans_lt (gt.trans hv)
  simp only [exterior, coeff_add, coeff_monomial_apply, coeff_eq_zero_of_natDegree_lt high,
    ite_eq_right (show j+2 ≠ v by dsimp [n] at hv; omega), ite_eq_right (show j+4 ≠ v by dsimp [n] at hv; omega),
    ite_eq_right (show m+2 ≠ v by dsimp [n] at hv; omega), zero_add]

/-- The whole family converges coefficient by coefficient for bounded
calibrations. A limit of the controls themselves is unnecessary. -/
theorem exterior_coeff_tendsto {P : ℝ[X]} (m j k : ℕ) (c b : ℝ)
    {lam θ : ℝ → ℝ} {M : ℝ} (bounded : ∀ᶠ R in atTop, |lam R| ≤ M ∧ |θ R| ≤ M) :
    Tendsto (fun R => (exterior P m j c b R (lam R) (θ R)).coeff k) atTop (𝓝 (P.coeff k)) := by
  have vanish {u : ℝ → ℝ} {K : ℝ} {p : ℕ} (pos : p ≠ 0)
      (hu : ∀ᶠ R in atTop, |u R| ≤ K) : Tendsto (fun R => u R/R^p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop pos) :
        Tendsto (fun R : ℝ => K/R^p) atTop (𝓝 0))
    filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R bound rp
    rw [abs_div, abs_of_pos (pow_pos rp _)]
    exact div_le_div_of_nonneg_right bound (pow_pos rp _).le
  have first : Tendsto (fun R => (lam R+θ R-b)/R^2) atTop (𝓝 0) := by
    apply vanish (K := M+M+|b|) (by decide)
    filter_upwards [bounded] with R hR
    rw [sub_eq_add_neg]
    calc |lam R + θ R + -b| ≤ |lam R + θ R| + |-b| := abs_add_le .. 
      _ ≤ M+M+|b| := by
        rw [abs_neg]
        exact add_le_add_left ((abs_add_le ..).trans (add_le_add hR.1 hR.2)) _
  have second : Tendsto (fun R => -lam R/R^4) atTop (𝓝 0) :=
    vanish (K := M) (by decide) (bounded.mono fun R hR => by simpa using hR.1)
  have third : Tendsto (fun R : ℝ => (-c*(m:ℝ)/((m:ℝ)+2))/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have select (d : ℕ) {u : ℝ → ℝ} (limit : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun R => if d=k then u R else 0) atTop (𝓝 0) := by
    by_cases e : d=k
    · simpa [e] using limit
    · simp [e]
  have sum := (((tendsto_const_nhds (x := P.coeff k)).add (select (j+2) first)).add
    (select (j+4) second)).add (select (m+2) third)
  simpa only [exterior, coeff_add, coeff_monomial_apply, add_zero] using sum

/-- Conversion of the squared deficit in the upstream theorem to the
ordinary height gap. The correction is uniformly bounded on a compact
positive height interval, even for exponentially small gaps. -/
theorem log_gap_correction {k h h₀ low high : ℝ}
    (lp : 0 < low) (lh : low ≤ h) (lh₀ : low ≤ h₀) (hk : h < k) (h₀k : h₀ < k)
    (cap : k ≤ high) :
    |Real.log (upperDeficit k h / upperDeficit k h₀) -
      Real.log ((k-h)/(k-h₀))| ≤ Real.log (high/low) := by
  have hp := lp.trans_le lh
  have h₀p := lp.trans_le lh₀
  have kp := hp.trans hk
  have highp := kp.trans_le cap
  have a := sub_pos.mpr hk
  have e := sub_pos.mpr h₀k
  have bp := add_pos kp hp
  have dp := add_pos kp h₀p
  have factor : upperDeficit k h / upperDeficit k h₀ = (k-h)/(k-h₀)*((k+h)/(k+h₀)) := by
    rw [show upperDeficit k h = (k-h)*(k+h)/2 by unfold upperDeficit; ring,
      show upperDeficit k h₀ = (k-h₀)*(k+h₀)/2 by unfold upperDeficit; ring]
    field_simp
  rw [factor, Real.log_mul (div_pos a e).ne' (div_pos bp dp).ne', add_sub_cancel_left]
  have bound {v w : ℝ} (lv : v ≤ high) (lw : low ≤ w) (wp : 0 < k+w) :
      (k+v)/(k+w) ≤ high/low := by
    rw [div_le_div_iff₀ wp lp]
    calc (k+v)*low ≤ (high+high)*low := mul_le_mul_of_nonneg_right (add_le_add cap lv) lp.le
      _ = high*(low+low) := by ring
      _ ≤ high*(k+w) := mul_le_mul_of_nonneg_left (add_le_add (lh.trans hk.le) lw) highp.le
  apply abs_le.mpr
  constructor
  · rw [neg_le, ← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos dp bp) (bound (h₀k.le.trans cap) lh bp)
  · exact Real.log_le_log (div_pos bp dp) (bound (hk.le.trans cap) lh₀ dp)


/-- Apply the audited estimate to three genuine flights and express it
in the ordinary ordinate gaps of the frozen paper. The radial control
and the common positive bounds are explicit hypotheses. -/
theorem halfFlight_log_gap {P : ℝ[X]} {ε σ k h h₀ q v v₀ : ℝ}
    (A : HalfFlight (field P ε) σ k q) (D : HalfFlight (field P ε) σ h v)
    (D₀ : HalfFlight (field P ε) σ h₀ v₀) (ep : 0 < ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    {φ ν : ℝ → ℝ} (profile : ∀ r : ℝ, 0 ≤ r → φ (r^2/2)=P.eval (σ*r))
    {a b M N M₁ length low high : ℝ} (reg : DescentControl φ ν a (turnPotential P ε σ k) M N M₁)
    (ap : 0 ≤ a) (room : ε ≤ turnPotential P ε σ k-b) (mp : 0 ≤ M) (np : 0 < N) (m₁p : 0 ≤ M₁)
    (width : b-a ≤ length) (ht : turnPotential P ε σ h ∈ Icc a b) (ht₀ : turnPotential P ε σ h₀ ∈ Icc a b)
    (lp : 0 < low) (lo : low ≤ h) (lo₀ : low ≤ h₀) (below : h < k) (below₀ : h₀ < k) (cap : k ≤ high) :
    |Real.log ((k-h)/(k-h₀)) + (∫ x in turnPotential P ε σ h₀..turnPotential P ε σ h, ν x^2)/ε| ≤
      ratioError M N M₁ length low high + Real.log (high/low) := by
  have action := A.log_deficit_ratio D D₀ ep unit zero profile reg ap room mp np m₁p width
    ht ht₀ lp ⟨lo.trans below.le,cap⟩ ⟨lo,below.le.trans cap⟩ ⟨lo₀,below₀.le.trans cap⟩
  have adjust := log_gap_correction lp lo lo₀ below below₀ cap
  obtain ⟨al,ar⟩ := abs_le.mp action
  obtain ⟨bl,br⟩ := abs_le.mp adjust
  apply abs_le.mpr
  constructor <;> linarith only [al, ar, bl, br]

/-- A finite set of simple compact matches keeps one distinct orbit
in each of the prescribed height windows as the outer scale increases.
The controls can vary with scale within any fixed bound. -/
theorem exterior_preserves_matches {P : ℝ[X]} {m j k : ℕ} (zero : P.eval 0=0)
    (degree : P.natDegree = m) {c b M : ℝ} {lam θ : ℝ → ℝ}
    (bounds : ∀ᶠ R in atTop, |lam R| ≤ M ∧ |θ R| ≤ M)
    (h v lo hi : Fin k → ℝ) (inside : ∀ i, h i ∈ Ioo (lo i) (hi i)) (distinct : Function.Injective h)
    (right : ∀ i, HalfFlight (field P 1) 1 (h i) (v i))
    (left : ∀ i, HalfFlight (field P 1) (-1) (h i) (v i))
    (simple : ∀ i, deriv (lowerHit (field P 1) 1) (h i) ≠ deriv (lowerHit (field P 1) (-1)) (h i)) :
    ∀ᶠ R in atTop, MarkedOrbitsIn lo hi (Hilbert16Target.HyperbolicLimitCycle
      (field (exterior P m j c b R (lam R) (θ R)) 1)) := by
  let n := max (m+2) (j+4)
  let F := fun R => exterior P m j c b R (lam R) (θ R)
  let coeffs := fun R (i : Exponent n) => (F R).coeff i
  let base := fun i : Exponent n => P.coeff i
  have conv : Tendsto coeffs atTop (𝓝 base) := tendsto_pi_nhds.mpr
    (fun i => exterior_coeff_tendsto m j i c b bounds)
  have baseP : polynomial n base = P := polynomial_of_coeffs zero (by dsimp [n]; omega)
  have persists := persist_simple_matches_in (polynomial n) (polynomial_zero n)
    (smooth_coefficient_field (Finset.Icc 1 n)) base h v lo hi inside distinct
    (fun i => baseP.symm ▸ right i) (fun i => baseP.symm ▸ left i) (fun i => baseP.symm ▸ simple i)
  filter_upwards [conv.eventually persists] with R family
  have ub : (F R).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro s hs
    have high : P.natDegree < s := by dsimp [n] at hs; omega
    simp only [F,exterior, coeff_add, coeff_monomial_apply, coeff_eq_zero_of_natDegree_lt high,
      ite_eq_right (show j+2 ≠ s by dsimp [n] at hs; omega),
      ite_eq_right (show j+4 ≠ s by dsimp [n] at hs; omega),
      ite_eq_right (show m+2 ≠ s by dsimp [n] at hs; omega),zero_add]
  have eq : polynomial n (coeffs R) = F R := polynomial_of_coeffs (by simp [F,zero]) ub
  change MarkedOrbitsIn lo hi (Hilbert16Target.HyperbolicLimitCycle (field (F R) 1))
  rw [← eq]
  exact family

end ClassicalLienard
