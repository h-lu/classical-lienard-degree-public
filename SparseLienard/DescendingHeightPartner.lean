module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalLevelSelection
public import SparseLienard.UpperDeficitTransport
public import SparseLienard.PotentialProfile

public section

/-! Inverting the actual upper intercept as a function of descending
turn height. The inverse stays on the same physical section. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential markedLaunch
set_option maxHeartbeats 650000

theorem DescendingMark.upper_continuous_at_height {P ε σ H z l r k} (S : DescendingMark P ε σ H z)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (desc : DescendsOn P σ l r) (loc : z∈Ioo l r)
    (hit : S.flight.path S.time 1=k) : ContinuousAt (upperAtLevel P ε σ l r) k := by
  let f := fun v : ℝ × ℝ => P.eval (σ*v.2)-v.1
  have ps : ContDiff ℝ ∞ P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P ∞
  have sm : ContDiff ℝ 1 f := ((ps.of_le (by simp : (1:ℕ∞ω)≤∞)).comp (contDiff_const.mul contDiff_snd)).sub contDiff_fst
  have je : HasDerivAt (fun x => f (k,x)) (σ*P.derivative.eval (σ*z)) z := by
    simpa only [f,mul_one,one_mul,Function.comp_def,mul_comm σ] using
      ((P.hasDerivAt (σ*z)).comp z ((hasDerivAt_id z).const_mul σ)).sub_const k
  obtain ⟨ρ,base,smooth,level,_⟩ := regular_scalar_level_at sm.contDiffAt
    (show f (k,z)=0 from sub_eq_zero.mpr (S.turning.symm.trans hit)) je (desc z (Ioo_subset_Icc_self loc)).ne
  have actual := S.flight.smooth_markedLaunch (P := fun _ : ℝ => P) (ps.comp contDiff_snd) ep unit
    (fun _ => zero) smooth (S.radius.trans base.symm)
  have stays : ∀ᶠ v in 𝓝 k, ρ v∈Ioo l r := smooth.continuousAt (isOpen_Ioo.mem_nhds (base ▸ loc : ρ k∈Ioo l r))
  apply actual.continuousAt.congr_of_eventuallyEq
  filter_upwards [level,stays] with v eq inside
  rw [upperAtLevel,levelRadius_eq desc inside (sub_eq_zero.mp eq)]

/-- Upper section order follows from the order of two actual turning radii
on one side. No global return domain is required. -/
theorem HalfFlight.launch_lt_of_radius_lt {P : ℝ[X]} {ε σ h k b c : ℝ}
    (S : HalfFlight (field P ε) σ h b) (T : HalfFlight (field P ε) σ k c)
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1) (order : turnRadius P ε σ h<turnRadius P ε σ k) : h<k := by
  have zero := ((double_zero_iff _).mp dvd).1
  have early : turnPotential P ε σ h<turnPotential P ε σ k := by
    have rp : 0≤turnRadius P ε σ h := Real.sqrt_nonneg _
    linarith only [S.turnRadius_sq ep zero,T.turnRadius_sq ep zero,pow_lt_pow_left₀ order rp (by decide : 2≠0)]
  obtain ⟨φ,g,_,df,profile,_⟩ := exists_potential_profile dvd σ
  have fc : Continuous φ := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  obtain ⟨A,_⟩ := T.upper_turn_graph ep unit zero profile
  obtain ⟨D,_⟩ := S.upper_turn_graph ep unit zero profile
  simpa only [A.launch,D.launch] using A.later_above D early fc.continuousOn 0 (left_mem_Icc.mpr D.positive.le)

/-- The lower physical level has a strictly higher launch. -/
theorem DescendingMark.launch_lt_of_height_gt {P ε σ H z z' l r h k}
    (S : DescendingMark P ε σ H z) (T : DescendingMark P ε σ H z')
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1) (desc : DescendsOn P σ l r)
    (hs : z∈Ioo l r) (ht : z'∈Ioo l r) (sh : S.flight.path S.time 1=h) (th : T.flight.path T.time 1=k)
    (lt : k<h) : S.upper<T.upper := by
  have val : P.eval (σ*z')<P.eval (σ*z) := by rw [← S.turning,← T.turning,sh,th]; exact lt
  have order : z<z' := by
    by_contra! rev
    exact val.not_ge (desc.strictAntiOn.antitoneOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) rev)
  exact S.flight.launch_lt_of_radius_lt T.flight dvd ep unit (by rw [S.radius,T.radius]; exact order)

/-- The unique height in an open bracket attaining the prescribed launch.
The witness includes a physical half-flight and the ordinate at its turn. -/
theorem exists_unique_descending_partner {P : ℝ[X]} {ε σ H l r a b h : ℝ} (ep : 0<ε)
    (unit : σ*σ=1) (zero : P.eval 0=0) (desc : DescendsOn P σ l r) (ab : a<b)
    (shots : ∀ v∈Icc a b, ∃ z∈Ioo l r, ∃ S : DescendingMark P ε σ H z, S.flight.path S.time 1=v)
    (low : upperAtLevel P ε σ l r b<h) (high : h<upperAtLevel P ε σ l r a) :
    ∃! v, v∈Ioo a b ∧ ∃ z∈Ioo l r, ∃ S : DescendingMark P ε σ H z, S.upper=h ∧ S.flight.path S.time 1=v := by
  have cont : ContinuousOn (upperAtLevel P ε σ l r) (Icc a b) := by
    intro v hv
    obtain ⟨z,hz,S,hit⟩ := shots v hv
    exact (S.upper_continuous_at_height ep unit zero desc hz hit).continuousWithinAt
  obtain ⟨v,hv,level⟩ := intermediate_value_Ioo' ab.le cont ⟨low,high⟩
  obtain ⟨z,hz,S,hit⟩ := shots v (Ioo_subset_Icc_self hv)
  have launch := (S.upperAtLevel_eq unit desc hz hit).symm.trans level
  refine ⟨v,⟨hv,z,hz,S,launch,hit⟩,?_⟩
  rintro y ⟨_,u,_,T,other,turn⟩
  have eq : u=z := T.radius.symm.trans ((congrArg (turnRadius P ε σ) (other.trans launch.symm)).trans S.radius)
  rw [← turn,T.turning,eq,← S.turning,hit]

/-- A strict margin between two approximations of scaled log ratios orders
the corresponding positive gaps to their shared calibration value. -/
theorem deficit_lt_of_log_margin {x y q μ a b e f : ℝ} (xp : 0<x) (yp : 0<y)
    (qp : 0<q) (scale : 0<μ) (left : |μ*Real.log (x/q)-a|≤e) (right : |μ*Real.log (y/q)-b|≤f)
    (margin : e+f<b-a) : x<y := by
  by_contra! rev
  rw [Real.log_div xp.ne' qp.ne'] at left
  rw [Real.log_div yp.ne' qp.ne'] at right
  have cmp := sub_le_sub_right (Real.log_le_log yp rev) (Real.log q)
  linarith only [(abs_le.mp left).2,(abs_le.mp right).1,margin,mul_le_mul_of_nonneg_left cmp scale.le]

theorem launch_lt_of_deficit_gt {K a b : ℝ} (bp : 0<b)
    (lt : (K^2-b^2)/2<(K^2-a^2)/2) : a<b := by
  by_contra! rev
  linarith only [lt,pow_le_pow_left₀ bp.le rev 2]

end SparseLienard
