module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyPrefix

@[expose] public section

/-! Compact convergence and an integrable power tail for depth integrals.
The cutoff and the majorant can be shared by a whole varying family. -/
noncomputable section
namespace SparseLienard
open Filter Set MeasureTheory Polynomial
open scoped Topology

/-- Convergence of a half-line integral with local continuity at the
limiting parameter and one common power majorant on the exterior. -/
theorem halfLineIntegral_tendsto_of_power_tail {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {t : ι → ℝ} (zero : Tendsto t l (𝓝 0)) (f : ℝ → ℝ → ℝ)
    (localCont : ∀ x≥0, ContinuousAt (fun z : ℝ × ℝ => f z.1 z.2) (0,x))
    (meas : ∀ u, Measurable (f u)) {K c d : ℝ} (kp : 0<K) (hd : d < -1)
    (tail : ∀ᶠ i in l, ∀ x≥K, |f (t i) x|≤c*x^d) :
    Tendsto (fun i => ∫ x in Ioi (0:ℝ), f (t i) x) l (𝓝 (∫ x in Ioi (0:ℝ), f 0 x)) := by
  have fc : ContinuousOn (fun x => |f 0 x|) (Icc 0 K) := by
    intro x hx
    exact (((localCont x hx.1).comp (continuousAt_const.prodMk continuousAt_id)).abs).continuousWithinAt
  obtain ⟨p,_,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr kp.le) fc
  let M := |f 0 p|+1
  have compact : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x ∈ Icc 0 K, |f u x|<M := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have le : |f 0 x| ≤ |f 0 p| := best hx
    exact (localCont x hx.1).abs.eventually_lt continuousAt_const (le.trans_lt (lt_add_one _))
  let B := fun x : ℝ => if x≤K then M else c*x^d
  have int : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi kp.le]
    apply IntegrableOn.union
    · refine (integrableOn_const (s := Ioc (0:ℝ) K) (μ := volume) (C := M) (by simp [Real.volume_Ioc])).congr_fun ?_ measurableSet_Ioc
      intro x hx; simp [B,hx.2]
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hd kp).const_mul c)
        (fun x hx => by simp [B,not_le.mpr (show K<x from hx)]) measurableSet_Ioi
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact .of_forall fun i => (meas _).aestronglyMeasurable
  · filter_upwards [zero.eventually compact,tail] with i core far
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have xp : 0<x := hx
    rw [Real.norm_eq_abs]
    by_cases h : x≤K
    · exact (core x ⟨xp.le,h⟩).le.trans_eq (ite_eq_left h).symm
    · exact (far x (le_of_not_ge h)).trans_eq (ite_eq_right h).symm
  · exact int
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact (localCont x (show 0<x from hx).le).tendsto.comp (zero.prodMk_nhds tendsto_const_nhds)

/-- A common power majorant for a varying depth density gives continuity of its
actual integral through a positive denominator at the limiting profile. -/
theorem depthIntegral_tendsto_of_power_tail {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {t : ι → ℝ} (zero : Tendsto t l (𝓝 0)) {E Q : ℝ → ℝ → ℝ}
    (ce : Continuous (fun z : ℝ × ℝ => E z.1 z.2)) (cq : Continuous (fun z : ℝ × ℝ => Q z.1 z.2))
    {H K c d : ℝ} (den : ∀ x≥0, 0<H+E 0 x) (kp : 0<K) (hd : d < -1)
    (tail : ∀ᶠ i in l, ∀ x≥K, |x*Q (t i) x/(H+E (t i) x)^2|≤c*x^d) :
    Tendsto (fun i => depthIntegral (E (t i)) (Q (t i)) H) l (𝓝 (depthIntegral (E 0) (Q 0) H)) := by
  have num : Continuous (fun z : ℝ × ℝ => z.2*Q z.1 z.2) := continuous_snd.mul cq
  have denom : Continuous (fun z : ℝ × ℝ => (H+E z.1 z.2)^2) := (continuous_const.add ce).pow 2
  exact halfLineIntegral_tendsto_of_power_tail zero (fun u x => x*Q u x/(H+E u x)^2) (by
    intro x hx; exact num.continuousAt.div denom.continuousAt (pow_ne_zero 2 (den x hx).ne')) (by
    intro u
    have into : Continuous (fun x : ℝ => (u,x)) := continuous_const.prodMk continuous_id
    exact (num.comp into).measurable.div (denom.comp into).measurable) kp hd tail

/-- The rescaled lower-degree terms, extended polynomially to zero inverse scale. -/
def dilatedRemainder (P : ℝ[X]) (d : ℕ) (t r : ℝ) : ℝ :=
  ∑ i ∈ P.support, P.coeff i*t^(d-i)*r^i

theorem dilatedRemainder_continuous (P : ℝ[X]) (d : ℕ) :
    Continuous (fun z : ℝ × ℝ => dilatedRemainder P d z.1 z.2) := by
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)

theorem dilatedRemainder_zero {P : ℝ[X]} {d : ℕ} (deg : P.natDegree<d) (r : ℝ) :
    dilatedRemainder P d 0 r=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have lt := (le_natDegree_of_mem_supp i hi).trans_lt deg
  simp [zero_pow (show d-i≠0 by omega)]

theorem dilatedRemainder_inverse {P : ℝ[X]} {d : ℕ} (deg : P.natDegree≤d) {S : ℝ} (sp : 0<S) (r : ℝ) :
    dilatedRemainder P d S⁻¹ r=P.eval (S*r)/S^d := by
  rw [eval_eq_sum]; unfold dilatedRemainder Polynomial.sum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have le := (le_natDegree_of_mem_supp i hi).trans deg
  dsimp only
  rw [mul_pow,inv_pow,show S^d=S^(d-i)*S^i by rw [← pow_add,Nat.sub_add_cancel le]]
  field_simp

theorem polynomial_remainder_on_tail {P : ℝ[X]} {d : ℕ} (deg : P.natDegree<d) {c : ℝ} (hc : 0<c) :
    ∀ᶠ x : ℝ in atTop, |P.eval x|≤c*x^d := by
  have hd : P.degree<(X^d : ℝ[X]).degree := (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr deg)).trans_eq (degree_X_pow d).symm
  have lim : Tendsto (fun x : ℝ => P.eval x/x^d) atTop (𝓝 0) := by
    simpa using P.div_tendsto_atTop_zero_of_degree_lt hd
  filter_upwards [lim.abs.eventually_lt_const (by simpa using hc),eventually_gt_atTop (0:ℝ)] with x hx xp
  rw [abs_div,abs_of_pos (pow_pos xp d)] at hx
  exact ((div_lt_iff₀ (pow_pos xp _)).mp hx).le

/-- Cancellation of the common positive shape in the numerator and twice
in the denominator gives the integrable tail of the true depth integrand. -/
theorem depth_density_power_bound {E Q H r m A c b : ℝ} {d p : ℕ}
    (rp : 0<r) (hp : 0 < H) (mp : 0 < m) (ma : m≤A) (cp : 0<c) (bp : 0≤b)
    (floor : c*r^d*A≤E) (odd : |Q|≤b*r^p*A) :
    |r*Q/(H+E)^2| ≤ (b/c^2/m)*r^((p:ℝ)+1-2*d) := by
  have ap := mp.trans_le ma
  have low := mul_pos (mul_pos cp (pow_pos rp d)) ap
  have ep := low.trans_le floor
  have poweq : r^((p:ℝ)+1-2*d) = r*r^p/(r^d)^2 := by
    rw [Real.rpow_sub rp, Real.rpow_add rp,Real.rpow_natCast,Real.rpow_one,
      mul_comm (2:ℝ) d,Real.rpow_mul rp.le,Real.rpow_two,Real.rpow_natCast,mul_comm]
  rw [abs_div,abs_mul,abs_of_pos rp,abs_of_nonneg (sq_nonneg (H+E)),poweq]
  calc
    _ ≤ r*(b*r^p*A)/(c*r^d*A)^2 := by
      apply div_le_div₀ (mul_nonneg rp.le (mul_nonneg (mul_nonneg bp (pow_nonneg rp.le _)) ap.le)) (mul_le_mul_of_nonneg_left odd rp.le)
        (sq_pos_of_pos low) (pow_le_pow_left₀ low.le (by linarith) 2)
    _ = (b/c^2*(r*r^p/(r^d)^2))/A := by field_simp
    _ ≤ (b/c^2*(r*r^p/(r^d)^2))/m := div_le_div_of_nonneg_left (by positivity) mp ma
    _ = _ := by ring

end SparseLienard
