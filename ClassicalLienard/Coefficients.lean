module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Persistence
public import SparseLienard.ClassicalRealization

@[expose] public section

/-! Coefficients are indexed by the actual exponents `1, ..., n`. All lower
coordinates are free, including at a base polynomial with missing monomials. -/
noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology

abbrev Exponent (n : ℕ) := ↥(Finset.Icc 1 n)
abbrev Coefficients (n : ℕ) := Exponent n → ℝ

def polynomial (n : ℕ) (a : Coefficients n) : ℝ[X] := primitive (Finset.Icc 1 n) a

theorem polynomial_zero (n : ℕ) (a : Coefficients n) : (polynomial n a).eval 0 = 0 := by
  simp [polynomial, ← coeff_zero_eq_eval_zero, coeff_primitive]

theorem polynomial_natDegree_le (n : ℕ) (a : Coefficients n) : (polynomial n a).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [polynomial, coeff_primitive, not_le.mpr hk]

theorem exact_degree_of_top_ne {n : ℕ} {a : Coefficients n} (top : (polynomial n a).coeff n ≠ 0) :
    (polynomial n a).natDegree = n :=
  le_antisymm (polynomial_natDegree_le n a) (le_natDegree_of_ne_zero top)

theorem polynomial_of_coeffs {P : ℝ[X]} {n : ℕ} (zero : P.eval 0 = 0) (degree : P.natDegree ≤ n) :
    polynomial n (fun i => P.coeff i) = P := by
  ext k
  rw [polynomial, coeff_primitive]
  split_ifs with inside
  · rfl
  · rcases k with _ | k
    · simpa only [coeff_zero_eq_eval_zero] using zero.symm
    · have above : n < k + 1 := by simpa using inside
      exact (coeff_eq_zero_of_natDegree_lt (degree.trans_lt above)).symm

theorem continuous_top (n : ℕ) : Continuous (fun a : Coefficients n => (polynomial n a).coeff n) := by
  simp only [polynomial, coeff_primitive]
  split <;> fun_prop

/-- Each vector in the same open set has the stated number of distinct
isolated periodic images with non-unit transverse multiplier. -/
def OpenCycles (n k : ℕ) : Prop :=
  ∃ U : Set (Coefficients n), IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U,
    (polynomial n a).coeff n ≠ 0 ∧ (polynomial n a).natDegree = n ∧ hasCycles (polynomial n a) k

theorem rational_in_open {n : ℕ} {U : Set (Coefficients n)} (op : IsOpen U) (inh : U.Nonempty) :
    ∃ a : Exponent n → ℚ, (fun i => (a i : ℝ)) ∈ U := by
  have dense : DenseRange (fun a : Exponent n → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact dense.exists_mem_open op inh

/-- An explicit rendering of the physical predicate, with a rational
member of the very open set that works for every coefficient vector. -/
theorem OpenCycles.physical {n k : ℕ} (family : OpenCycles n k) :
    ∃ U : Set (Coefficients n), IsOpen U ∧ U.Nonempty ∧
      (∃ a : Exponent n → ℚ, (fun i => (a i : ℝ)) ∈ U) ∧ ∀ a ∈ U,
        (polynomial n a).coeff n ≠ 0 ∧ (polynomial n a).natDegree = n ∧
        ∃ O : Fin k → Set Plane, Function.Injective O ∧
          ∀ i, ClassicalHyperbolicOrbit (polynomial n a) (O i) := by
  obtain ⟨U, op, inh, all⟩ := family
  refine ⟨U, op, inh, rational_in_open op inh, fun a ha => ?_⟩
  obtain ⟨top, degree, O, injective, orbit⟩ := all a ha
  exact ⟨top, degree, O, injective, fun i => classical_hyperbolic_orbit (orbit i)⟩

/-- A simple physical match in each of a finite list of distinct heights
at one exact-degree field persists in the full coefficient space. -/
theorem openCycles_of_matches {P : ℝ[X]} {n k : ℕ} (zero : P.eval 0 = 0)
    (degree : P.natDegree = n) (top : P.coeff n ≠ 0)
    (h b : Fin k → ℝ) (distinct : Function.Injective h)
    (right : ∀ i, HalfFlight (field P 1) 1 (h i) (b i))
    (left : ∀ i, HalfFlight (field P 1) (-1) (h i) (b i))
    (simple : ∀ i, deriv (lowerHit (field P 1) 1) (h i) ≠ deriv (lowerHit (field P 1) (-1)) (h i)) :
    OpenCycles n k := by
  let a : Coefficients n := fun i => P.coeff i
  have base : polynomial n a = P := polynomial_of_coeffs zero degree.le
  have near := persist_simple_matches (polynomial n) (polynomial_zero n)
    (smooth_coefficient_field (Finset.Icc 1 n)) a h b distinct
    (fun i => base.symm ▸ right i) (fun i => base.symm ▸ left i) (fun i => base.symm ▸ simple i)
  have nz : ∀ᶠ v in 𝓝 a, (polynomial n v).coeff n ≠ 0 :=
    (continuous_top n).continuousAt.eventually_ne (base.symm ▸ top)
  obtain ⟨U, good, op, mem⟩ := mem_nhds_iff.mp (nz.and near)
  exact ⟨U, op, ⟨a,mem⟩, fun v hv =>
    ⟨(good hv).1, exact_degree_of_top_ne (good hv).1, (good hv).2⟩⟩

end ClassicalLienard
