module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Coefficients

@[expose] public section

/-! The normalized octic seed in Lemma 4.1. The small parameter t is
the positive square root of the paper's η. -/
noncomputable section
namespace ClassicalLienard.Octic
open Set Polynomial Filter
open scoped Topology

def R : ℝ[X] := C (3/2 : ℝ)*X*(1-X^2)
def B : ℝ[X] := C 5*X^3*(1-X^2)*(1-C (13/10 : ℝ)*X^2)
def H : ℝ[X] := X^5*(1-C (65/49 : ℝ)*X^2)
def D : ℝ[X] := C 2 + C (304/17 : ℝ)*X^2 - C (440/17 : ℝ)*X^4
def Z : ℝ[X] := C (60166953/4624 : ℝ)*(X^2-X^4)
def g : ℝ := 147/2

def E (t : ℝ) : ℝ[X] :=
  C (9/16 : ℝ)*X^4 - C (3/4 : ℝ)*X^6 + C (9/32 : ℝ)*X^8 +
  C (t^2)*(X^2 + C (76/17 : ℝ)*X^4 - C (220/51 : ℝ)*X^6) +
  C (t^3*(60166953/4624))*(C (1/4 : ℝ)*X^4 - C (1/6 : ℝ)*X^6)

def oddPart (t : ℝ) : ℝ[X] := C (t^2)*B + C (g*t^3)*H

theorem even_slope (t x : ℝ) :
    (E t).derivative.eval x = x*(R.eval x ^ 2 + t^2*D.eval x + t^3*Z.eval x) := by
  simp [E,R,D,Z, derivative_mul, derivative_sub, derivative_add, derivative_pow]
  ring

theorem base_values :
    R.derivative.eval 1 = -3 ∧ B.derivative.eval 1 = 3 ∧ g*H.eval 1 = -24 ∧ D.eval 1 = -6 := by
  norm_num [R,B,H,g,D,derivative_mul]

private theorem primitive_integral (p q : ℝ[X]) (identity : ∀ x : ℝ, q.derivative.eval x = p.eval x) :
    (∫ x in (0:ℝ)..1, p.eval x) = q.eval 1 - q.eval 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => identity x ▸ q.hasDerivAt x)
    (p.continuous.intervalIntegrable ..)

def moment (u v : ℝ[X]) := ∫ x in (0:ℝ)..1, u.eval x * v.derivative.eval x

private theorem moment_of_primitive (u v q : ℝ[X])
    (ok : ∀ x : ℝ, q.derivative.eval x = u.eval x*v.derivative.eval x) :
    moment u v = q.eval 1 - q.eval 0 := by
  simpa only [moment, eval_mul] using primitive_integral (u*v.derivative) q (by simpa only [eval_mul] using ok)


private theorem moment_R_B : moment (R^2) B = (0 : ℝ) := by
  let q : ℝ[X] :=
    C (63/8 : ℝ)*X^13 +
    C (-243/8 : ℝ)*X^11 +
    C (351/8 : ℝ)*X^9 +
    C (-225/8 : ℝ)*X^7 +
    C (27/4 : ℝ)*X^5
  rw [moment_of_primitive (R^2) B q (by
    intro x
    simp [q,R,B,derivative_mul]
    ring)]
  norm_num [q]

private theorem moment_R_H : moment (R^2) H = (0 : ℝ) := by
  let q : ℝ[X] :=
    C (-45/28 : ℝ)*X^13 +
    C (135/28 : ℝ)*X^11 +
    C (-135/28 : ℝ)*X^9 +
    C (45/28 : ℝ)*X^7
  rw [moment_of_primitive (R^2) H q (by
    intro x
    simp [q,R,H,derivative_mul]
    ring)]
  norm_num [q]

private theorem moment_D_B : moment D B = (0 : ℝ) := by
  let q : ℝ[X] :=
    C (-1820/17 : ℝ)*X^11 +
    C (4348/17 : ℝ)*X^9 +
    C (-3219/17 : ℝ)*X^7 +
    C (521/17 : ℝ)*X^5 +
    C (10 : ℝ)*X^3
  rw [moment_of_primitive D B q (by
    intro x
    simp [q,D,B,derivative_mul]
    ring)]
  norm_num [q]

private theorem moment_Z_B : moment Z B = (-86821/136 : ℝ) := by
  let q : ℝ[X] :=
    C (-497744793/9248 : ℝ)*X^11 +
    C (688577351/4624 : ℝ)*X^9 +
    C (-1246315455/9248 : ℝ)*X^7 +
    C (180500859/4624 : ℝ)*X^5
  rw [moment_of_primitive Z B q (by
    intro x
    simp [q,Z,B,derivative_mul]
    ring)]
  norm_num [q]

private theorem moment_D_H : moment D H = (2848/2499 : ℝ) := by
  let q : ℝ[X] :=
    C (2600/119 : ℝ)*X^11 +
    C (-11720/357 : ℝ)*X^9 +
    C (8430/833 : ℝ)*X^7 +
    C (2 : ℝ)*X^5
  rw [moment_of_primitive D H q (by
    intro x
    simp [q,D,H,derivative_mul]
    ring)]
  norm_num [q]

theorem balanced_moments :
    moment (R^2) B = 0 ∧ moment (R^2) H = 0 ∧ moment D B = 0 ∧
    4*(moment Z B + g*moment D H) = -9*(493/2) := by
  refine ⟨moment_R_B,moment_R_H,moment_D_B,?_⟩
  rw [moment_Z_B,moment_D_H]
  norm_num [g]

theorem seed_degrees {t : ℝ} (pt : 0 < t) (small : t < 1/15) :
    (E t).natDegree = 8 ∧ (E t).coeff 8 = 9/32 ∧
    (oddPart t).natDegree = 7 ∧ 0 < (oddPart t).coeff 7 := by
  have first : (E t).coeff 8 = 9/32 := by
    simp only [E, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    norm_num
  have odd_expanded : oddPart t =
      C (5*t^2)*X^3 + C ((-23/2)*t^2 + g*t^3)*X^5 +
      C ((13/2)*t^2 - (65/49)*g*t^3)*X^7 := by
    apply Polynomial.funext
    intro x
    simp [oddPart,B,H]
    ring
  have top : (oddPart t).coeff 7 = (13/2)*t^2 - (65/49)*g*t^3 := by
    rw [odd_expanded]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    norm_num
  have pos : 0 < (oddPart t).coeff 7 := by
    rw [top, g]
    have : 0 < (13/2 : ℝ)*(1-15*t) := by nlinarith
    nlinarith [mul_pos (sq_pos_of_pos pt) this]
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero (first.trans_ne (by norm_num))),first,
    le_antisymm ?_ (le_natDegree_of_ne_zero pos.ne'), pos⟩
  · unfold E
    compute_degree
  · rw [odd_expanded]
    compute_degree

end ClassicalLienard.Octic
