module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Coefficients

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter SparseLienard
open scoped Topology ENNReal

/-- At the degrees of Theorem 1.1 the ceiling is positive. -/
def lowerBound (n : ℕ) : ℕ := ⌈((7 : ℝ) * n - 48) / 2⌉₊

theorem lowerBound_odd (t : ℕ) : lowerBound (11 + 2*t) = 15 + 7*t := by
  apply (Nat.ceil_eq_iff (by omega : 15 + 7*t ≠ 0)).mpr
  rw [show 15 + 7*t - 1 = 14 + 7*t by omega]
  push_cast
  constructor <;> linarith

theorem lowerBound_even (t : ℕ) : lowerBound (12 + 2*t) = 18 + 7*t := by
  apply (Nat.ceil_eq_iff (by omega : 18 + 7*t ≠ 0)).mpr
  rw [show 18 + 7*t - 1 = 17 + 7*t by omega]
  push_cast
  constructor <;> linarith

/-- The supremum takes finite orbit families in one exact-degree field.
It is allowed to be infinite. -/
def hyperbolicSup (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : Coefficients n, ⨆ (_ : (polynomial n a).coeff n ≠ 0),
    ⨆ k : ℕ, ⨆ (_ : hasCycles (polynomial n a) k), (k : ℝ≥0∞)

theorem OpenCycles.le_hyperbolicSup {n k : ℕ} (family : OpenCycles n k) :
    (k : ℝ≥0∞) ≤ hyperbolicSup n := by
  obtain ⟨_, _, ⟨a, ha⟩, good⟩ := family
  obtain ⟨nz, _, cycles⟩ := good a ha
  exact le_iSup_of_le a (le_iSup_of_le nz (le_iSup_of_le k (le_iSup_of_le cycles le_rfl)))

theorem liminf_of_degree_bound (bound : ∀ n ≥ 14, OpenCycles n (lowerBound n)) :
    (7/2 : ℝ≥0∞) ≤ liminf (fun n : ℕ => hyperbolicSup n / n) atTop := by
  have ratio : Tendsto (fun n : ℕ => (7/2 : ℝ) - 24 / n) atTop (𝓝 (7/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (7/2 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (24 : ℝ) / n) atTop (𝓝 0))
  have below : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((7/2 : ℝ) - 24/n) ≤ hyperbolicSup n / n := by
    filter_upwards [eventually_ge_atTop 14] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [show (7/2 : ℝ) - 24/n = (((7 : ℝ)*n-48)/2)/n by field_simp; ring,
      ENNReal.ofReal_div_of_pos np, ENNReal.ofReal_natCast]
    apply ENNReal.div_le_div_right
    have fromCeil := ENNReal.ofReal_le_ofReal (Nat.le_ceil (((7 : ℝ)*n-48)/2))
    exact (by simpa [lowerBound] using fromCeil : ENNReal.ofReal (((7 : ℝ)*n-48)/2) ≤ (lowerBound n : ℝ≥0∞)).trans
      (bound n hn).le_hyperbolicSup
  have limit := (ENNReal.tendsto_ofReal ratio).liminf_eq
  have inequality := liminf_le_liminf below
  rw [limit, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] at inequality
  simpa using inequality

/-- The target includes a rational member in each witnessing coefficient
neighborhood, the full physical orbit semantics, and the exact-degree liminf. -/
def MainClaim : Prop :=
  (∀ n ≥ 14, ∃ U : Set (Coefficients n), IsOpen U ∧ U.Nonempty ∧
    (∃ a : Exponent n → ℚ, (fun i => (a i : ℝ)) ∈ U) ∧ ∀ a ∈ U,
      (polynomial n a).coeff n ≠ 0 ∧ (polynomial n a).natDegree = n ∧
      ∃ O : Fin (lowerBound n) → Set Hilbert16Target.Plane, Function.Injective O ∧
        ∀ i, ClassicalHyperbolicOrbit (polynomial n a) (O i)) ∧
  (7/2 : ℝ≥0∞) ≤ liminf (fun n : ℕ => hyperbolicSup n / n) atTop

theorem degree_bound_of_parity_families
    (odd : ∀ t, OpenCycles (11+2*t) (15+7*t))
    (even : ∀ t, OpenCycles (12+2*t) (18+7*t)) : ∀ n ≥ 14, OpenCycles n (lowerBound n) := by
  intro n hn
  rcases Nat.even_or_odd n with par | par
  · have repr : n = 12 + 2*((n-12)/2) := by obtain ⟨k, hk⟩ := par; omega
    let t := (n-12)/2
    change n = 12+2*t at repr
    simpa only [repr, lowerBound_even] using even t
  · have repr : n = 11 + 2*((n-11)/2) := by obtain ⟨k, hk⟩ := par; omega
    let t := (n-11)/2
    change n = 11+2*t at repr
    simpa only [repr, lowerBound_odd] using odd t

theorem mainClaim_of_parity_families
    (odd : ∀ t, OpenCycles (11+2*t) (15+7*t))
    (even : ∀ t, OpenCycles (12+2*t) (18+7*t)) : MainClaim := by
  have bound := degree_bound_of_parity_families odd even
  exact ⟨fun n hn => (bound n hn).physical, liminf_of_degree_bound bound⟩

end ClassicalLienard
