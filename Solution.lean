module
public import Mathlib
public import ClassicalLienard.MainTheorem

/-!
# Hyperbolic limit cycles at exact polynomial degree

Here n is the exact degree of the primitive P of the damping polynomial.
All n real coefficients vary. Only the highest coefficient must be nonzero.
The low-degree statement is Corollary 1.2 of the main paper.
-/

@[expose] public section
noncomputable section

namespace LienardDegree

open Set Filter Polynomial
open scoped ENNReal

/-- The two real coordinates are indexed by 0 and 1. -/
abbrev Plane := Fin 2 → ℝ

/-- Components of a polynomial vector field in the plane. -/
abbrev VectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

/-- The field with components y − P(x) and −x. -/
def field (P : ℝ[X]) : VectorField :=
  ![MvPolynomial.X 1 - P.eval₂ MvPolynomial.C (MvPolynomial.X 0),
    -MvPolynomial.C (1 : ℝ) * MvPolynomial.X 0]

/-- Evaluate the vector field at a real point. -/
def velocity (X : VectorField) (z : Plane) : Plane :=
  fun i => MvPolynomial.eval z (X i)

/-- The trace of the Jacobian, equal to −P'(x) for the field above. -/
def divergence (X : VectorField) (z : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv i (X i))

/-- A nonconstant solution in physical time on all of ℝ with positive period T. -/
def PeriodicSolution (X : VectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (velocity X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t

/-- An orbit is the image of a periodic trajectory. -/
def PeriodicOrbit (X : VectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O

/-- Some open neighborhood contains no other entire periodic orbit of this field. -/
def Isolated (X : VectorField) (O : Set Plane) : Prop :=
  ∃ V : Set Plane, IsOpen V ∧ O ⊆ V ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ V → O' = O

/-- An isolated periodic orbit with nonzero integral of divergence over a period.
The exponential of this integral is the transverse multiplier. -/
def Hyperbolic (X : VectorField) (O : Set Plane) : Prop :=
  Isolated X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

/-- The same cycle condition written out in the physical Liénard coordinates. -/
def PhysicalCycle (P : ℝ[X]) (O : Set Plane) : Prop :=
  Isolated (field P) O ∧
  ∃ (γ : ℝ → Plane) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
    (∀ t, HasDerivAt γ ![γ t 1 - P.eval (γ t 0), -(γ t 0)] t) ∧
    (∃ s t, γ s ≠ γ t) ∧ Set.range γ = O ∧
    Real.exp (∫ t in (0 : ℝ)..T, -P.derivative.eval (γ t 0)) ≠ 1

/-- The indices of the coefficients of x through xⁿ. -/
abbrev Exponent (n : ℕ) := ↥(Finset.Icc 1 n)

/-- The full real coefficient space with its product topology. -/
abbrev Coefficients (n : ℕ) := Exponent n → ℝ

/-- The primitive with zero constant term and the specified n coefficients. -/
def polynomial (n : ℕ) (a : Coefficients n) : ℝ[X] :=
  ∑ i : Exponent n, monomial (i : ℕ) (a i)

/-- The count in Theorem 1.1. Its real argument is positive for n ≥ 14. -/
def lowerBound (n : ℕ) : ℕ := ⌈((7 : ℝ) * n - 48) / 2⌉₊

/-- At least k distinct hyperbolic orbit images for the one polynomial P. -/
def HasCycles (P : ℝ[X]) (k : ℕ) : Prop :=
  ∃ O : Fin k → Set Plane, Function.Injective O ∧ ∀ i, Hyperbolic (field P) (O i)

/-- Supremum over actual finite cycle families with nonzero degree-n coefficient.
The value is allowed to be infinite. -/
def hyperbolicSup (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : Coefficients n, ⨆ (_ : (polynomial n a).coeff n ≠ 0),
    ⨆ k : ℕ, ⨆ (_ : HasCycles (polynomial n a) k), (k : ℝ≥0∞)

/-- A nonempty open family of exact degree n, each member with at least k cycles. -/
def OpenCycles (n k : ℕ) : Prop :=
  ∃ U : Set (Coefficients n), IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U,
    (polynomial n a).coeff n ≠ 0 ∧ (polynomial n a).natDegree = n ∧
      HasCycles (polynomial n a) k

/-- Theorem 1.1. At each degree the same open family contains a rational
vector. The asymptotic bound concerns the hyperbolic supremum at exact degree. -/
theorem theorem_1_1 :
    (∀ n : ℕ, 14 ≤ n → ∃ U : Set (Coefficients n), IsOpen U ∧ U.Nonempty ∧
      (∃ a : Exponent n → ℚ, (fun i => (a i : ℝ)) ∈ U) ∧ ∀ a ∈ U,
        (polynomial n a).coeff n ≠ 0 ∧ (polynomial n a).natDegree = n ∧
        ∃ O : Fin (lowerBound n) → Set Plane, Function.Injective O ∧
          ∀ i, PhysicalCycle (polynomial n a) (O i)) ∧
    (7 / 2 : ℝ≥0∞) ≤ liminf (fun n : ℕ => hyperbolicSup n / n) atTop := ClassicalLienard.main_theorem

/-- Corollary 1.2. The five lower bounds obtained from the octic construction. -/
theorem corollary_1_2 :
    OpenCycles 8 9 ∧ OpenCycles 10 10 ∧ OpenCycles 11 15 ∧
    OpenCycles 12 18 ∧ OpenCycles 13 22 := ClassicalLienard.octic_low_degrees

end LienardDegree
