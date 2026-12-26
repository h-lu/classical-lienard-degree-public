module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CanonicalHit
public import SparseLienard.FiniteFlight
public import SparseLienard.FiniteGap
public import SparseLienard.LowerBarrier

@[expose] public section

/-! Limiting lower-axis hits of the ordinary physical returns.
A single parabolic lower barrier for the whole family gives a finite
limit at infinite launch. No infinite-radius trajectory is presupposed. -/

noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- At the axis, the manuscript's two vanishing conditions are exactly
divisibility of the polynomial primitive by the square of the variable. -/
theorem double_zero_iff (P : ℝ[X]) : X^2 ∣ P ↔ P.eval 0=0 ∧ P.derivative.eval 0=0 := by
  have deriv0 : P.derivative.eval 0=P.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp
  rw [X_pow_dvd_iff,deriv0,← coeff_zero_eq_eval_zero]
  exact ⟨fun h => ⟨h 0 (by decide),h 1 (by decide)⟩,
    fun h k hk => by interval_cases k <;> first | exact h.1 | exact h.2⟩

/-- A lower parabola only has to bound the profile at radii visited by the flight. -/
theorem HalfFlight.parabolic_barrier_on_orbit {P : ℝ[X]} {ε σ h b a m : ℝ}
    (H : HalfFlight (field P ε) σ h b) (unit : σ*σ=1) (positive : 0<a)
    (start : m-ε/(2*a) ≤ h) (profile : ∀ t ∈ Ioo 0 H.time,
      m+a*(σ*H.path t 0)^2 ≤ P.eval (σ*(σ*H.path t 0))) :
    ∀ t ∈ Icc 0 H.time, m-ε/(2*a)+a*(σ*H.path t 0)^2 ≤ H.path t 1 := by
  let r := fun t => σ*H.path t 0
  let y := fun t => H.path t 1
  let low := m-ε/(2*a)
  let w := fun t => y t-(low+a*(r t)^2)
  let v := fun t => -ε*r t-2*a*r t*(y t-P.eval (σ*r t))
  have rc : ContinuousOn r (Icc 0 H.time) := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have yc := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have cont : ContinuousOn w (Icc 0 H.time) := yc.sub (continuousOn_const.add (continuousOn_const.mul (rc.pow 2)))
  have initial : 0≤w 0 := by simpa [w,r,y,low,H.start] using start
  have derivW (t : ℝ) (ht : t ∈ Ioo 0 H.time) : HasDerivAt w (v t) t := by
    have tm : t ∈ Icc 0 H.time := ⟨ht.1.le,ht.2.le⟩
    have dr := H.radial_velocity unit ht
    have dy := hasDerivAt_pi.mp ((H.solves t tm).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) 1
    convert! dy.sub (((dr.pow 2).const_mul a).const_add low) using 1
    simp [v,y,r,← mul_assoc,unit]; ring
  have up (t : ℝ) (ht : t ∈ Ioo 0 H.time) (neg : w t < 0) : 0 ≤ v t := by
    have rt : 0<r t := H.side t ht
    have profile' : m+a*(r t)^2 ≤ P.eval (σ*r t) := profile t ht
    change y t-(low+a*(r t)^2)<0 at neg
    have excess : ε/(2*a) ≤ P.eval (σ*r t)-y t := by dsimp [low] at neg; linarith
    have cmp := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) positive)).mp excess
    dsimp only [v]
    nlinarith only [mul_le_mul_of_nonneg_right cmp rt.le]
  intro t ht
  have mid : Ioo 0 t ⊆ Ioo 0 H.time := Ioo_subset_Ioo_right ht.2
  have e := nonneg_of_deriv_on_negative (f := w) (d := v) ht.1
    (cont.mono (Icc_subset_Icc_right ht.2)) initial
    (fun u hu => derivW u (mid hu)) (fun u hu => up u (mid hu))
  exact sub_nonneg.mp e

/-- A parabolic minorant for the primitive bounds the entire physical leg. -/
theorem HalfFlight.parabolic_barrier {P : ℝ[X]} {ε σ h b a m : ℝ}
    (H : HalfFlight (field P ε) σ h b) (unit : σ*σ=1) (positive : 0<a)
    (start : m-ε/(2*a) ≤ h) (profile : ∀ x ≥ (0:ℝ), m+a*x^2 ≤ P.eval (σ*x)) :
    ∀ t ∈ Icc 0 H.time, m-ε/(2*a)+a*(σ*H.path t 0)^2 ≤ H.path t 1 :=
  H.parabolic_barrier_on_orbit unit positive start (fun t ht => profile _ (H.side t ht).le)

/-- The parabolic barrier bounds every physical lower hit uniformly. -/
theorem HalfFlight.parabolic_lower_bound {P : ℝ[X]} {ε σ h b a m : ℝ}
    (H : HalfFlight (field P ε) σ h b) (unit : σ*σ=1) (positive : 0<a)
    (start : m-ε/(2*a) ≤ h) (profile : ∀ x ≥ (0:ℝ), m+a*x^2 ≤ P.eval (σ*x)) :
    m-ε/(2*a) ≤ b := by
  simpa [H.finish] using
    H.parabolic_barrier unit positive start profile H.time (right_mem_Icc.mpr H.time_pos.le)

/-- The infimum uses only realized positive launches when every positive
launch returns. Clipping below one does not affect the limit at infinity. -/
def ordinaryLimit (P : ℝ[X]) (ε σ : ℝ) : ℝ :=
  ⨅ h : ℝ, lowerHit (field P ε) σ (max h 1)

/-- The tail growth in Lemma 2.3(i) implies an everywhere-valid quadratic
minorant with the same positive quadratic coefficient. -/
theorem quadratic_minorant_of_power_tail {P : ℝ[X]} {σ c d K : ℝ}
    (hc : 0<c) (hd : 2≤d) (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) :
    ∃ m ≤ (0:ℝ), ∀ r ≥ (0:ℝ), m+c*r^2 ≤ P.eval (σ*r) := by
  let R := max 1 K
  let f := fun r : ℝ => P.eval (σ*r)-c*r^2
  have cont : Continuous f := (P.continuous.comp (continuous_const.mul continuous_id)).sub
    (continuous_const.mul (continuous_id.pow 2))
  have nonempty : (Icc (0:ℝ) R).Nonempty := nonempty_Icc.mpr (zero_le_one.trans (le_max_left _ _))
  obtain ⟨x,hx,minimal⟩ := isCompact_Icc.exists_isMinOn nonempty cont.continuousOn
  refine ⟨min 0 (f x),min_le_left _ _,?_⟩
  intro r hr
  rcases le_total r R with small|large
  · have le := (min_le_right 0 (f x)).trans (minimal (show r ∈ Icc 0 R from ⟨hr,small⟩))
    dsimp [f] at le ⊢; linarith
  · have square : r^2 ≤ r^d := by
      simpa using Real.rpow_le_rpow_of_exponent_le ((le_max_left 1 K).trans large) hd
    linarith [min_le_left (0:ℝ) (f x),mul_le_mul_of_nonneg_left square hc.le,
      tail r ((le_max_right 1 K).trans large)]

/-- Every positive launch has a real first half-flight. The ordinary
lower hits converge from strictly above to one finite, strictly negative
limit. The exponent may be any real number at least two. -/
theorem ordinary_return_limit {P : ℝ[X]} {ε σ c d K : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2≤d)
    (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) :
    (∀ h>0, Nonempty (HalfFlight (field P ε) σ h (lowerHit (field P ε) σ h))) ∧
    Tendsto (lowerHit (field P ε) σ) atTop (𝓝 (ordinaryLimit P ε σ)) ∧
    ordinaryLimit P ε σ < 0 ∧ ∀ h>0, ordinaryLimit P ε σ < lowerHit (field P ε) σ h := by
  obtain ⟨m,neg,barrier⟩ := quadratic_minorant_of_power_tail hc hd tail
  let B := lowerHit (field P ε) σ
  have existsFlight (h : ℝ) (hh : 0<h) : Nonempty (HalfFlight (field P ε) σ h (B h)) := by
    let R := 1+max 1 ((h-m)/c)
    have big : 1≤R := by dsimp [R]; linarith [le_max_left (1:ℝ) ((h-m)/c)]
    have grow : (h-m)/c < R := by dsimp [R]; linarith [le_max_right (1:ℝ) ((h-m)/c)]
    have level : h < P.eval (σ*R) := by
      have sq : R ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (zero_le_one.trans big)]
      linarith [(div_lt_iff₀ hc).mp grow,mul_le_mul_of_nonneg_left sq hc.le,barrier R (zero_le_one.trans big)]
    obtain ⟨b,⟨H⟩⟩ := halfFlight_of_radius_barrier divisible he unit hh (zero_lt_one.trans_le big) level
    change Nonempty (HalfFlight _ _ _ (lowerHit _ _ _))
    rw [lowerHit_eq H]; exact ⟨H⟩
  have anti : StrictAntiOn B (Ioi 0) := fun h hh k hk lt =>
    (existsFlight h hh).some.lower_lt_of_launch (existsFlight k hk).some he unit divisible lt
  let f := fun h : ℝ => B (max h 1)
  have pos (h : ℝ) : 0 < max h 1 := zero_lt_one.trans_le (le_max_right _ _)
  have fa : Antitone f := fun h k hk => anti.antitoneOn (pos h) (pos k) (max_le_max_right 1 hk)
  have bounded : BddBelow (range f) := by
    refine ⟨m-ε/(2*c),?_⟩
    rintro _ ⟨h,rfl⟩
    apply (existsFlight _ (pos h)).some.parabolic_lower_bound unit hc _ barrier
    linarith [div_pos he (mul_pos (by norm_num : (0:ℝ)<2) hc),pos h]
  have limit : Tendsto B atTop (𝓝 (ordinaryLimit P ε σ)) := by
    apply (tendsto_atTop_ciInf fa bounded).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh
    simp [f,max_eq_left hh]
  have above (h : ℝ) (hh : 0<h) : ordinaryLimit P ε σ < B h := by
    have le := ciInf_le bounded (h+1)
    change ordinaryLimit P ε σ ≤ B (max (h+1) 1) at le
    rw [max_eq_left (by linarith)] at le
    exact le.trans_lt (anti hh (show h+1 ∈ Ioi 0 by change 0<h+1; linarith) (by linarith))
  exact ⟨existsFlight,limit,(above 1 zero_lt_one).trans (existsFlight 1 zero_lt_one).some.lower_neg,above⟩

end SparseLienard
