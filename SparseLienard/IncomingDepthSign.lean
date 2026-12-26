module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingDepthVariation

public section

/-! Transfer of a nonzero full depth integral to actual incoming
intercepts, uniformly under a second-order relative profile error. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

/-- One smallness threshold covers all admissible profile remainders and
restoring strengths. The signed integral is calculated from E and Q. -/
theorem incoming_depth_sign {E Q : ℝ → ℝ} {H m A B : ℝ} (mp : 0 < m)
    (an : 0≤A) (bn : 0≤B) (me : Measurable E) (mq : Measurable Q)
    (floor : ∀ r≥0, m≤H+E r) (int : IntegrableOn (fun r => r/(H+E r)) (Ioi 0))
    (nz : depthIntegral E Q H≠0) :
    ∃ T>0, ∀ t∈Ioo (0:ℝ) T, ∀ ε∈Ioc (0:ℝ) (t^2), ∀ (Δ yp ym : ℝ → ℝ), Measurable Δ →
      (∀ r≥0, |Δ r|≤A*t*(H+E r)) → (∀ r≥0, |Δ r-t*Q r|≤B*t^2*(H+E r)) →
      IncomingGraph (fun r => E r+Δ r) ε (-H) yp →
      IncomingGraph (fun r => E r-Δ r) ε (-H) ym →
      0<depthIntegral E Q H*(yp 0-ym 0) := by
  let J := depthIntegral E Q H
  let M := ∫ r in Ioi (0:ℝ), r/(H+E r)
  let K := 8*M^2/m+(4*A^3+2*B)*M
  have mn : 0≤M := setIntegral_nonneg measurableSet_Ioi fun r hr => div_nonneg
    (show 0<r from hr).le (mp.trans_le (floor r (show 0<r from hr).le)).le
  have kn : 0≤K := by dsimp only [K]; positivity
  have jp : 0< |J| := abs_pos.mpr nz
  let T := min 1 (min (1/(2*(A+1))) (|J|/(K+1)))
  have Tpos : 0<T := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨T,Tpos,?_⟩
  intro t ht ε he Δ yp ym md rel rem Y Z
  have tp := ht.1
  have tl : t<1 := ht.2.trans_le (min_le_left _ _)
  have ha := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ep := he.1
  have scale : A*t≤1/2 := by
    have small : t*(2*(A+1))<1 := (lt_div_iff₀ (by positivity)).mp ha
    linarith only [small,tp]
  have room : t*K< |J| := by
    have small : t*(K+1)< |J| := (lt_div_iff₀ (by positivity)).mp hb
    linarith only [small,tp]
  have est := physical_negative_depth_variation Y Z ep.le mp tp (mul_nonneg an tp.le)
    scale me mq md floor rel rem int
  change |yp 0-ym 0-2*ε*t*J|≤8*ε^2*M^2/m+ε*(4*(A*t)^3+2*(B*t^2))*M at est
  have err : |yp 0-ym 0-2*ε*t*J| < ε*t*|J| := by
    apply est.trans_lt
    calc
      _ ≤ ε*t^2*K := by
        dsimp only [K]
        have strength := mul_le_mul_of_nonneg_right he.2 (show 0≤8*ε*(M^2/m) by positivity)
        have shape := mul_le_mul_of_nonneg_right tl.le (show 0≤4*ε*A^3*t^2*M by positivity)
        simp only [div_eq_mul_inv] at strength ⊢
        linarith only [strength,shape]
      _ < _ := by convert mul_lt_mul_of_pos_left room (mul_pos ep tp) using 1; ring
  rcases lt_or_gt_of_ne nz with neg|pos
  · rw [abs_of_neg neg] at err
    exact mul_pos_of_neg_of_neg neg (by linarith only [(abs_lt.mp err).2,mul_neg_of_pos_of_neg (mul_pos ep tp) neg])
  · rw [abs_of_pos pos] at err
    exact mul_pos pos (by linarith only [(abs_lt.mp err).1,mul_pos (mul_pos ep tp) pos])

end SparseLienard
