module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FocusReturn
public import SparseLienard.NegativeDepthReturn
public import SparseLienard.IncomingMassLimit

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory Hilbert16Target
open scoped Topology

/-- Uniform power lower bound on either reflected side at one fixed polynomial. -/
theorem even_polynomial_tail {P : ℝ[X]} {m : ℕ} (degree : P.natDegree = m) (ev : Even m)
    (cp : 0 < P.leadingCoeff) {σ : ℝ} (side : σ=1 ∨ σ= -1) :
    ∃ K, ∀ x ≥ K, (P.leadingCoeff/2)*x^(m:ℝ) ≤ P.eval (σ*x) := by
  have tail {Q : ℝ[X]} (dq : Q.natDegree=m) (lc : Q.leadingCoeff=P.leadingCoeff) :
      ∃ K, ∀ x ≥ K, (P.leadingCoeff/2)*x^(m:ℝ) ≤ Q.eval x := by
    have nz : Q ≠ 0 := fun e => (lc ▸ cp.ne') (by simp [e])
    have deg : Q.degree = (X^m : ℝ[X]).degree := by simp [degree_eq_natDegree nz,dq]
    have ratio := Q.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (Q := X^m) deg
    have limit : Tendsto (fun x : ℝ => Q.eval x / x^m) atTop (𝓝 P.leadingCoeff) := by simpa [lc] using ratio
    apply eventually_atTop.mp
    filter_upwards [tendsto_const_nhds.eventually_lt limit (half_lt_self cp),eventually_gt_atTop (0:ℝ)]
      with x bound xp
    simpa only [Real.rpow_natCast] using ((lt_div_iff₀ (pow_pos xp _)).mp bound).le
  rcases side with rfl | rfl
  · simpa using tail degree rfl
  · have d : (P.comp (-X)).natDegree = m := by simp [natDegree_comp,degree]
    have lc : (P.comp (-X)).leadingCoeff = P.leadingCoeff := by simp [degree,ev.neg_pow]
    simpa using tail d lc

private theorem incoming_cuts_of_focus {P : ℝ[X]} {ε σ c d K : ℝ} (zero : P.eval 0=0)
    (focus : |P.derivative.eval 0| < 2*Real.sqrt ε) (ep : 0 < ε) (unit : σ*σ=1)
    (cp : 0<c) (dp : 2<d) (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) (h : ℝ) :
    ∀ᶠ R in atTop, ∀ u ≤ h, ∃ y : ℝ → ℝ, InwardGraphOn (fun r => P.eval (σ*r)) ε (Icc 0 R) y ∧ y R = u := by
  obtain ⟨m,_,profile⟩ := quadratic_minorant_of_power_tail cp dp.le tail
  have qc : Continuous (fun r : ℝ => P.eval (σ*r)) := P.continuous.comp (continuous_const.mul continuous_id)
  have coercive : Tendsto (fun r : ℝ => P.eval (σ*r)) atTop atTop := by
    apply tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,tail⟩)
    exact (tendsto_rpow_atTop (by linarith : 0 < d)).const_mul_atTop cp
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((h-m+ε/(2*c))/c)] with R big large
  have rp := zero_le_one.trans big
  obtain ⟨s,past,sp,start⟩ := ((eventually_turn_past (P := P) ep unit zero rp).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (m-ε/(2*c))))).exists
  obtain ⟨_,⟨F⟩⟩ := halfFlight_of_coercive_focus zero ep focus unit sp coercive
  obtain ⟨T,tm,tv,_⟩ := F.unique_turn zero ep
  have tr := sub_eq_zero.mp tv
  obtain ⟨g,G,_,low⟩ := F.inward_graph_with_bound (f := fun r => m-ε/(2*c)+c*r^2) ep unit zero tm tr (past F tm tr)
    (F.parabolic_barrier unit cp start profile)
  have sq : R ≤ R^2 := by nlinarith only [mul_nonneg rp (sub_nonneg.mpr big)]
  have lift : h ≤ g R := by
    linarith only [(div_le_iff₀ cp).mp large,mul_le_mul_of_nonneg_left sq cp.le,low R (right_mem_Icc.mpr rp)]
  intro u hu
  obtain ⟨y,Y,yR,_⟩ := G.shoot_below qc.continuousOn ep.le (right_mem_Icc.mpr rp) (hu.trans lift)
  exact ⟨y,Y,yR⟩

theorem incoming_family_of_focus {P : ℝ[X]} {ε σ c d K : ℝ} (zero : P.eval 0=0)
    (focus : |P.derivative.eval 0| < 2*Real.sqrt ε) (ep : 0 < ε) (unit : σ*σ=1)
    (cp : 0<c) (dp : 2<d) (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) :
    Nonempty (IncomingFamily (fun r => P.eval (σ*r)) ε) := by
  have solutions (h : ℝ) := incoming_graph_of_cuts (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    ep.le cp dp tail (incoming_cuts_of_focus zero focus ep unit cp dp tail h)
  choose y G using solutions
  exact ⟨⟨y,G⟩⟩

/-- Genuine incoming graph with its physical clock and transverse axis
hit, at every real ordinate of the same focused coercive polynomial. -/
theorem incoming_physical {P : ℝ[X]} (zero : P.eval 0=0) (focus : |P.derivative.eval 0| < 2)
    (degree : 4 ≤ P.natDegree) (ev : Even P.natDegree) (cp : 0 < P.leadingCoeff)
    {σ : ℝ} (side : σ=1 ∨ σ= -1) (h : ℝ) :
    ∃ y : ℝ → ℝ, IncomingGraph (fun r => P.eval (σ*r)) 1 h y ∧
      (∀ z, IncomingGraph (fun r => P.eval (σ*r)) 1 h z → EqOn y z (Ici 0)) ∧ y 0 < 0 ∧
      ∃ T > 0, ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ p => σ • fieldValue (field P 1) p) (Ioc (-T) 0) ∧
        γ 0 = axis (y 0) ∧ StrictAntiOn (fun t => σ*γ t 0) (Ioc (-T) 0) ∧
        (∀ t ∈ Ioc (-T) 0, γ t 1=y (σ*γ t 0)) ∧
        Tendsto (fun t => σ*γ t 0) (𝓝[>] (-T)) atTop ∧ Tendsto (fun t => γ t 1) (𝓝[>] (-T)) (𝓝 h) := by
  obtain ⟨_,tail⟩ := even_polynomial_tail rfl ev cp side
  have dp : (2:ℝ) < P.natDegree := by exact_mod_cast (by omega : 2 < P.natDegree)
  have unit : σ*σ=1 := by rcases side with rfl | rfl <;> norm_num
  obtain ⟨F⟩ := incoming_family_of_focus zero (by simpa using focus) zero_lt_one unit (half_pos cp) dp tail
  let Y := F.solves h
  have neg := Y.graph.below 0 self_mem_Ici
  obtain ⟨T,tp,γ,_,ode,axisHit,anti,onGraph,radius,ordinate⟩ :=
    Y.physical_ray unit zero_le_one (half_pos cp) (by linarith : (1:ℝ)<P.natDegree) tail
  exact ⟨F.curve h,Y,fun _ => Y.unique zero_le_one (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn,
    by simpa [zero] using neg,T,tp,γ,ode,axisHit,anti,onGraph,radius,ordinate⟩

/-- Scaling r = w^(1/m) z in the integral majorant. -/
private theorem model_mass_scale (m : ℕ) (dm : m ≠ 0) (c : ℝ) {w : ℝ} (wp : 0 < w) :
    (∫ r in Ioi (0:ℝ), r/(w/2+c*r^m)) =
      w^(2/(m:ℝ)-1)*(∫ z in Ioi (0:ℝ), z/(1/2+c*z^m)) := by
  let R := w^((m:ℝ)⁻¹)
  have rp : 0<R := Real.rpow_pos_of_pos wp _
  have scale := integral_comp_mul_left_Ioi' (fun r : ℝ => r/(w/2+c*r^m)) 0 rp
  rw [mul_zero,smul_eq_mul] at scale
  have eq (z : ℝ) : R*z/(w/2+c*(R*z)^m) = (R/w)*(z/(1/2+c*z^m)) := by
    rw [mul_pow,show R^m=w from Real.rpow_inv_natCast_pow wp.le dm]
    rw [show w/2+c*(w*z^m) = w*(1/2+c*z^m) by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← scale]
  simp only [eq,integral_const_mul]
  have power : R*R = w^(2/(m:ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_add wp]; congr 1; ring
  rw [Real.rpow_sub wp,Real.rpow_one,← power]
  ring

/-- The actual lower hit obeys the O(w^(2/m-1)) estimate of Lemma 2.2(iii).
This form supplies the translated tail sign in the even-degree assembly. -/
theorem negative_entrance_bound {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (dm : 2 < m)
    (ev : Even m) (leading : 0 < P.leadingCoeff) {σ : ℝ} (side : σ=1 ∨ σ= -1)
    (F : IncomingFamily (fun r => P.eval (σ*r)) 1) :
    ∃ C > 0, ∀ᶠ w : ℝ in atTop, 0 ≤ -F.intercept (-w)-w ∧
      -F.intercept (-w)-w ≤ C*w^(2/(m:ℝ)-1) := by
  let c := P.leadingCoeff/2
  have cp : 0<c := half_pos leading
  obtain ⟨K,tail⟩ := even_polynomial_tail degree ev leading side
  let q := fun r : ℝ => P.eval (σ*r)
  have cont : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have mp : (2:ℝ) < m := by exact_mod_cast dm
  let A := max 1 K
  obtain ⟨z,hz,minimum⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one.trans (le_max_left 1 K)))
    (cont.sub (continuous_const.mul (continuous_id.pow m))).continuousOn (f := fun r => q r-c*r^m)
  let B := min 0 (q z-c*z^m)
  have floor (r : ℝ) (hr : 0 ≤ r) : B+c*r^m ≤ q r := by
    rcases le_total r A with inner | outer
    · have val := minimum (show r ∈ Icc 0 A from ⟨hr,inner⟩)
      change q z-c*z^m ≤ q r-c*r^m at val
      linarith only [val,min_le_right 0 (q z-c*z^m)]
    · have val : c*r^m ≤ q r := by simpa only [Real.rpow_natCast] using tail r ((le_max_right ..).trans outer)
      linarith only [val,show B ≤ 0 from min_le_left ..]
  let M := ∫ z in Ioi (0:ℝ), z/(1/2+c*z^m)
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (-2*B)] with w wp big
  have Y := F.solves (-w)
  have loss := Y.intercept_drop zero_le_one
  change 0 ≤ -F.curve (-w) 0-w ∧ -F.curve (-w) 0-w ≤ _
  have maj : IntegrableOn (fun r : ℝ => r/(w/2+c*r^m)) (Ioi 0) := by
    have qc : Continuous (fun r : ℝ => c*r^m) := by fun_prop
    simpa only [sub_neg_eq_add,add_comm] using radialMass_integrable qc (k := -(w/2)) (by linarith)
      (fun x xp => by linarith [mul_nonneg cp.le (pow_nonneg xp m)]) cp mp
      (K := 0) (fun x _ => by simp only [Real.rpow_natCast,le_refl])
  have cmp := setIntegral_mono_on loss.1 maj measurableSet_Ioi (fun r hr => by
    have rp : 0 < r := hr
    have gap : 0 < w/2+c*r^m := by positivity
    rw [one_mul]
    apply div_le_div_of_nonneg_left rp.le gap
    linarith only [Y.le_height zero_le_one rp.le,floor r rp.le,big])
  rw [loss.2,model_mass_scale m (by omega) c wp] at cmp
  have nonneg := Y.le_height zero_le_one (a := 0) le_rfl
  exact ⟨by linarith, (by linarith only [cmp] :
    -F.curve (-w) 0-w ≤ w^(2/(m:ℝ)-1)*M).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg wp.le _))⟩


theorem negative_entrance_limit {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (dm : 2 < m)
    (ev : Even m) (leading : 0 < P.leadingCoeff) {σ : ℝ} (side : σ=1 ∨ σ= -1)
    (F : IncomingFamily (fun r => P.eval (σ*r)) 1) :
    Tendsto (fun w => -F.intercept (-w)-w) atTop (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := negative_entrance_bound degree dm ev leading side F
  have mp : (2:ℝ) < m := by exact_mod_cast dm
  have exponent : 0 < 1-2/(m:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr mp)
  have decay := (tendsto_rpow_neg_atTop exponent).const_mul C
  apply squeeze_zero' (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  simpa only [neg_sub, mul_zero] using decay

theorem translated_entrance_limit {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (dm : 2 < m)
    (ev : Even m) (leading : 0 < P.leadingCoeff) (Δ : ℝ)
    (plus : IncomingFamily (fun r => P.eval (1*r)) 1)
    (minus : IncomingFamily (fun r => P.eval (-1*r)) 1) :
    Tendsto (fun w => -plus.intercept (-w) - (-minus.intercept (-w-Δ))) atTop (𝓝 (-Δ)) := by
  have p := negative_entrance_limit degree dm ev leading (.inl rfl) plus
  have m := (negative_entrance_limit degree dm ev leading (.inr rfl) minus).comp
    (tendsto_atTop_add_const_right atTop Δ tendsto_id)
  have limit := (p.sub m).sub_const Δ
  convert! limit using 2 with w
  · simp only [Function.comp_apply,id_eq,show ∀ u v : ℝ, -(u+v) = -u-v by intros; ring]; ring
  · ring

end ClassicalLienard
