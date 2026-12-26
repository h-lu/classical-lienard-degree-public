module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyAction

@[expose] public section

/-! Monomial responses at the start of the separated-valley construction.
The integral for negative incoming test depths is over the full positive
half-line. Dilation gives its exact dependence on depth. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory
open scoped Topology

/-- The depth variation `J(H)` for the even and odd profiles in the valley tests. -/
def depthIntegral (E Q : ℝ → ℝ) (H : ℝ) :=
  ∫ r in Ioi (0:ℝ), r*Q r/(H+E r)^2

/-- The reduced power integral is finite in the range needed
for the prefix construction, including its highest tested odd power. -/
theorem depth_monomial_integrable_at {d p : ℕ} (growth : p+2 < 2*d) {H : ℝ} (pos : 0<H) :
    IntegrableOn (fun r : ℝ => r*r^p/(H+r^d)^2) (Ioi 0) := by
  let f := fun r : ℝ => r*r^p/(H+r^d)^2
  have con : ContinuousOn f (Ici 0) := (continuousOn_id.mul (continuousOn_id.pow _)).div
    ((continuousOn_const.add (continuousOn_id.pow _)).pow 2)
    (fun r hr => pow_ne_zero 2 (ne_of_gt (by linarith [pow_nonneg (show 0≤r from hr) d] : 0<H+r^d)))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  apply IntegrableOn.union ((con.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have e : (p:ℝ)+1-2*d < -1 := by exact_mod_cast (show (p:ℤ)+1-2*d < -1 by omega)
  apply (integrableOn_Ioi_rpow_of_lt e zero_lt_one).mono'
    ((con.mono (show Ioi (1:ℝ) ⊆ Ici 0 from fun r hx => (zero_le_one : (0:ℝ)≤1).trans (show 1<r from hx).le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with r hr
  have rp : 0<r := zero_lt_one.trans (show 1<r from hr)
  have dp := pow_pos rp d
  have poweq : r^((p:ℝ)+1-2*d)=r*r^p/(r^d)^2 := by
    rw [Real.rpow_sub rp,Real.rpow_add rp,Real.rpow_natCast,Real.rpow_one,
      mul_comm (2:ℝ) d,Real.rpow_mul rp.le,Real.rpow_two,Real.rpow_natCast,mul_comm]
  change |r*r^p/(H+r^d)^2|≤_
  rw [abs_of_pos (div_pos (mul_pos rp (pow_pos rp _)) (sq_pos_of_pos (by positivity))),poweq]
  apply div_le_div_of_nonneg_left (mul_nonneg rp.le (pow_nonneg rp.le _)) (sq_pos_of_pos dp)
  exact pow_le_pow_left₀ dp.le (le_add_of_nonneg_left pos.le) 2

theorem depth_monomial_integrable {d p : ℕ} (growth : p+2 < 2*d) :
    IntegrableOn (fun r : ℝ => r*r^p/(1+r^d)^2) (Ioi 0) :=
  depth_monomial_integrable_at growth zero_lt_one

theorem depth_monomial_positive {d p : ℕ} (growth : p+2 < 2*d) :
    0 < depthIntegral (fun r => r^d) (fun r => r^p) 1 := by
  let f := fun r : ℝ => r*r^p/(1+r^d)^2
  have int := depth_monomial_integrable growth
  have nn (r : ℝ) (hr : r∈Ioi (0:ℝ)) : 0<f r := by
    have rp : 0<r := hr
    dsimp only [f]; positivity
  have pos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ)≤1) |>.mpr
      (int.mono_set Ioc_subset_Ioi_self)) (fun x hx => nn x hx.1) zero_lt_one
  rw [intervalIntegral.integral_of_le zero_le_one] at pos
  exact pos.trans_le (setIntegral_mono_set int
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx => (nn x hx).le) (ae_of_all _ fun _ => And.left))

/-- At depth `S^d` an odd monomial of degree `p` contributes a positive
constant times `S^(p+2)/(S^d)^2`, including its actual coefficient. -/
theorem depth_monomial_dilation (d p : ℕ) {S : ℝ} (sp : 0<S) (b : ℝ) :
    depthIntegral (fun r => r^d) (fun r => b*r^p) (S^d) =
      b*S^(p+2)/(S^d)^2*depthIntegral (fun r => r^d) (fun r => r^p) 1 := by
  let f := fun r : ℝ => r*(b*r^p)/(S^d+r^d)^2
  let g := fun r : ℝ => r*r^p/(1+r^d)^2
  have changeVar := integral_comp_mul_left_Ioi' f 0 sp
  rw [mul_zero,smul_eq_mul] at changeVar
  have point (r : ℝ) : f (S*r)=(b*S^(p+1)/(S^d)^2)*g r := by
    dsimp only [f,g]
    rw [mul_pow,mul_pow,← mul_one_add (S^d),mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, pow_succ]; ring
  change (∫ x in Ioi 0, f x) = _*∫ x in Ioi 0, g x
  rw [← changeVar]
  simp_rw [point]
  rw [integral_const_mul]
  ring

/-- Closed primitive for the uncapped action variation `U`. Here
`f_e=d r^e`, `e=d−2`, and the odd test is `Q=b r^p`. -/
theorem action_monomial_integral (e p : ℕ) {d b r : ℝ} (ep : e+p>0) :
    (∫ t in (0:ℝ)..r, d*b*((p:ℝ)-e)*t^(e+p-1)) =
      d*b*((p:ℝ)-e)/((p:ℝ)+e)*r^(e+p) := by
  rw [intervalIntegral.integral_const_mul,integral_pow, Nat.sub_add_cancel ep]
  rw [zero_pow (by omega : e+p≠0),sub_zero]
  rw [Nat.cast_sub (by omega : 1≤e+p)]
  push_cast; ring

end SparseLienard
