module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import Hilbert16.Target

@[expose] public section

/-! Polynomial primitives and the physical planar vector fields of R48. -/

noncomputable section

namespace SparseLienard

open Hilbert16Target Polynomial

/-- The second component is exactly `-εx`. Take `ε = 1` for the classical field. -/
def field (P : ℝ[X]) (ε : ℝ) : PolynomialVectorField :=
  ![MvPolynomial.X 1 - P.eval₂ MvPolynomial.C (MvPolynomial.X 0),
    -MvPolynomial.C ε * MvPolynomial.X 0]

@[simp] theorem eval_lift (P : ℝ[X]) (z : Plane) :
    MvPolynomial.eval z (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = P.eval (z 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

@[simp] theorem field_x (P : ℝ[X]) (ε : ℝ) (z : Plane) :
    fieldValue (field P ε) z 0 = z 1 - P.eval (z 0) := by simp [fieldValue, field]

@[simp] theorem field_y (P : ℝ[X]) (ε : ℝ) (z : Plane) :
    fieldValue (field P ε) z 1 = -ε * z 0 := by simp [fieldValue, field]

/-- Coordinates in the open positive half of the vertical axis. -/
def axis (h : ℝ) : Plane := ![0, h]

@[simp] theorem axis_x (h : ℝ) : axis h 0 = 0 := rfl
@[simp] theorem axis_y (h : ℝ) : axis h 1 = h := rfl

def upperAxis : Set Plane := {z | z 0 = 0 ∧ 0 < z 1}

theorem axis_injective : Function.Injective axis := fun _ _ e => congrFun e 1

@[simp] theorem axis_mem_upper {h : ℝ} : axis h ∈ upperAxis ↔ 0 < h := by
  simp [upperAxis]

end SparseLienard
