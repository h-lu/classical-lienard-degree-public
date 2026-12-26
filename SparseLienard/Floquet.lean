module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.HalfReturn

@[expose] public section

/-! Local return multiplier on the upper axis. The reconstruction and
Floquet theorems are from the pinned Hilbert16 and quartic developments. -/

noncomputable section
namespace SparseLienard

open Set Filter Hilbert16Target PlanarDynamics
open scoped Topology ContDiff

theorem smooth_axis : ContDiff ℝ ∞ axis := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

theorem deriv_axis (s : ℝ) : deriv axis s = axis 1 := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const s 0
  · exact hasDerivAt_id s

theorem axis_image : axis '' Ioi 0 = upperAxis := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact axis_mem_upper.mpr hh
  · rintro ⟨hx, hy⟩
    refine ⟨z 1, hy, ?_⟩
    ext i
    fin_cases i
    · exact hx.symm
    · rfl

/-- Only continuity of the two finite return functions is needed as input.
Reconstructing the flow upgrades both by transversality. This also gives
the physical multiplier at a unit-multiplier return. -/
theorem floquet_of_axisReturn {P ε} (hP : Polynomial.eval 0 P = 0)
    {U : Set ℝ} (hU : IsOpen U) {π τ : ℝ → ℝ}
    (hπ : ContinuousOn π U) (hτ : ContinuousOn τ U) (γ : ℝ → ℝ → Plane)
    (hode : ∀ s ∈ U, IsIntegralCurveOn (γ s) (fun _ => fieldValue (field P ε)) (Icc 0 (τ s)))
    (hstart : ∀ s ∈ U, γ s 0 = axis s)
    (hend : ∀ s ∈ U, γ s (τ s) = axis (π s))
    (hfirst : ∀ s ∈ U, IsFirstReturn (γ s) upperAxis (τ s))
    {a : ℝ} (ha : a ∈ U) (hfix : π a = a) :
    deriv π a = Real.exp (∫ t in (0 : ℝ)..τ a, divergence (field P ε) (γ a t)) ∧
    (deriv π a ≠ 1 → HyperbolicLimitCycle (field P ε) (γ a '' Icc 0 (τ a))) := by
  let X := field P ε
  have startPos (s : ℝ) (hs : s ∈ U) : 0 < s :=
    axis_mem_upper.mp (hstart s hs ▸ (hfirst s hs).starts)
  have endPos (s : ℝ) (hs : s ∈ U) : π s ∈ Ioi 0 :=
    axis_mem_upper.mp (hend s hs ▸ (hfirst s hs).returns)
  have tr (s : ℝ) (hs : s ∈ Ioi 0) :
      fieldValue X (axis s) 0 * deriv axis s 1 -
      fieldValue X (axis s) 1 * deriv axis s 0 ≠ 0 := by
    simpa [X, deriv_axis, hP] using hs.ne'
  obtain ⟨V,η,Ω,hV,hVc,haV,hVU,hΩ,strip,sm,ode,agree⟩ :=
    Hilbert16.smoothFlightReconstruction (fieldValue X) (Hilbert16.polynomialJacobian X).1
      U hU axis smooth_axis.contDiffOn τ hτ (fun s hs => (hfirst s hs).positive)
      γ hode hstart a ha
  have positive (s : ℝ) (hs : s ∈ V) := (hfirst s (hVU hs)).positive
  have beginAt (s : ℝ) (hs : s ∈ V) : η 0 s = axis s :=
    (agree s hs 0 ⟨le_rfl, (positive s hs).le⟩).trans (hstart s (hVU hs))
  have endAt (s : ℝ) (hs : s ∈ V) : η (τ s) s = axis (π s) :=
    (agree s hs _ ⟨(positive s hs).le, le_rfl⟩).trans (hend s (hVU hs))
  have out (s : ℝ) (hs : s ∈ V) := endPos s (hVU hs)
  obtain ⟨smoothπ, smoothτ⟩ := Hilbert16.smoothTransverseHit V (Ioi 0) hV isOpen_Ioi
    axis smooth_axis.contDiffOn π τ (hπ.mono hVU) (hτ.mono hVU) out η Ω hΩ sm
    (fun s hs => strip s hs _ ⟨(positive s hs).le, le_rfl⟩) endAt
    (fun s => fieldValue X (axis (π s)))
    (fun s hs => by
      simpa only [endAt s hs] using ode (τ s,s) (strip s hs _ ⟨(positive s hs).le, le_rfl⟩))
    (fun s hs => tr _ (out s hs))
  have embed : Topology.IsEmbedding (fun s : Ioi (0 : ℝ) => axis s) := by
    apply Topology.IsEmbedding.of_comp (smooth_axis.continuous.comp continuous_subtype_val)
      (continuous_apply 1)
    exact Topology.IsEmbedding.subtypeVal
  have inside : V ⊆ Ioi 0 := fun s hs => startPos s (hVU hs)
  have hM := (Hilbert16.returnMultiplierIdentity X (Ioi 0) V isOpen_Ioi ordConnected_Ioi
    hV hVc inside axis smooth_axis.contDiffOn embed tr π τ smoothπ smoothτ out positive
    η Ω hΩ strip sm ode beginAt endAt a haV hfix).1
  have hInt : (∫ t in (0 : ℝ)..τ a, divergence X (η t a)) =
      ∫ t in (0 : ℝ)..τ a, divergence X (γ a t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (positive a haV).le]
    exact fun t ht => congrArg (divergence X) (agree a haV t ht)
  refine ⟨hM.trans (congrArg Real.exp hInt), ?_⟩
  intro ne
  have avoid s (hs : s ∈ V) t (ht : t ∈ Ioo 0 (τ s)) : η t s ∉ axis '' Ioi 0 := by
    rw [axis_image, agree s hs t ⟨ht.1.le, ht.2.le⟩]
    exact (hfirst s (hVU hs)).avoids t ht
  obtain ⟨_,_,_,_,_,_,_,_,hyp,_⟩ :=
    (Hilbert16.floquetOrbitBridge X (Ioi 0) V isOpen_Ioi ordConnected_Ioi hV hVc inside
      axis smooth_axis.contDiffOn embed tr π τ smoothπ smoothτ out positive
      η Ω hΩ strip sm ode beginAt endAt avoid).1 a haV hfix ne
  exact (image_congr (agree a haV)) ▸ hyp

/-- Local inverse matching on the two lower ordinates. No inverse outside
the section neighborhood is needed. -/
theorem local_half_match {p m : ℝ → ℝ} {a : ℝ} (hp : ContDiffAt ℝ 1 p a)
    (hm : ContDiffAt ℝ 1 m a) (eq : p a = m a) (dm : deriv m a ≠ 0) :
    ∃ π : ℝ → ℝ, π a = a ∧ ContDiffAt ℝ 1 π a ∧
      (∀ᶠ h in 𝓝 a, m (π h) = p h) ∧ deriv π a = deriv p a / deriv m a := by
  let g : ℝ × ℝ → ℝ := fun z => m z.2 - p z.1
  have hg : ContDiffAt ℝ 1 g (a,a) := (hm.comp _ contDiffAt_snd).sub (hp.comp _ contDiffAt_fst)
  have d : deriv (fun t => g (a,t)) a ≠ 0 := by simpa [g] using dm
  obtain ⟨π,fix,reg,matchEq,_⟩ := exists_contDiffAt_time_of_transverse hg
    (show g (a,a) = 0 by simp [g, eq]) d
  have loc : ∀ᶠ h in 𝓝 a, m (π h) = p h := matchEq.mono fun _ h => sub_eq_zero.mp h
  refine ⟨π,fix,reg,loc, (eq_div_iff dm).mpr ?_⟩
  have hc := (hm.differentiableAt (by simp)).hasDerivAt
  have hd := (reg.differentiableAt (by simp)).hasDerivAt
  have hcπ : HasDerivAt m (deriv m a) (π a) := by rwa [fix]
  have chain := hcπ.comp a hd
  have hfun : m ∘ π =ᶠ[𝓝 a] p := loc
  have eqd := (chain.congr_of_eventuallyEq hfun.symm).deriv
  simpa [mul_comm] using eqd.symm

/-- A germ of physical half-flights with a specified time and lower ordinate. -/
def RealizesHalfNear (X : PolynomialVectorField) (σ a : ℝ) (b τ : ℝ → ℝ) : Prop :=
  ∀ᶠ h in 𝓝 a, ∃ r : HalfFlight X σ h (b h), r.time = τ h

private theorem join_equal_hits {X a c b d t u} (eq : b = d)
    (r : HalfFlight X 1 a b) (l : HalfFlight X (-1) c d) (rt : r.time = t) (lt : l.time = u) :
    ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 (t+u)) ∧
      γ 0 = axis a ∧ γ (t+u) = axis c ∧ IsFirstReturn γ upperAxis (t+u) := by
  subst d t u
  obtain ⟨γ,ode,start,finish,first,_⟩ := join_halves r l
  exact ⟨γ,ode,start,finish,first⟩

/-- R48 Lemma 2.1(i), from a local pair of physical half-returns. The
non-unit test is the inequality of the two half-return derivatives. -/
theorem cycle_of_matched_half_returns {P ε a} (hP : Polynomial.eval 0 P = 0)
    {p m tr tl : ℝ → ℝ} (R : RealizesHalfNear (field P ε) 1 a p tr)
    (L : RealizesHalfNear (field P ε) (-1) a m tl)
    (hp : ContDiffAt ℝ 1 p a) (hm : ContDiffAt ℝ 1 m a)
    (hr : ContDiffAt ℝ 1 tr a) (hl : ContDiffAt ℝ 1 tl a)
    (matchAt : p a = m a) (dm : deriv m a ≠ 0) :
    ∃ β : ℝ → Plane, PeriodicSolution (field P ε) β (tr a + tl a) ∧ β 0 = axis a ∧
      range β ∩ upperAxis = {axis a} ∧
      Real.exp (∫ t in (0 : ℝ)..(tr a + tl a), divergence (field P ε) (β t)) =
        deriv p a / deriv m a ∧
      (deriv p a ≠ deriv m a → HyperbolicLimitCycle (field P ε) (range β)) := by
  classical
  obtain ⟨π,fix,reg,matchEq,ratio⟩ := local_half_match hp hm matchAt dm
  have πnear : Tendsto π (𝓝 a) (𝓝 a) := by simpa only [fix] using reg.continuousAt.tendsto
  let X := field P ε
  let τ := fun h => tr h + tl (π h)
  have hτ : ContDiffAt ℝ 1 τ a := hr.add ((by rwa [fix] : ContDiffAt ℝ 1 tl (π a)).comp a reg)
  let good := fun (h : ℝ) (γ : ℝ → Plane) =>
    IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 (τ h)) ∧
    γ 0 = axis h ∧ γ (τ h) = axis (π h) ∧ IsFirstReturn γ upperAxis (τ h)
  have flights : ∀ᶠ h in 𝓝 a, ∃ γ, good h γ := by
    filter_upwards [R, πnear L, matchEq] with h right left eq
    obtain ⟨r,rt⟩ := right
    obtain ⟨l,lt⟩ := left
    exact join_equal_hits eq.symm r l rt lt
  let γ (h : ℝ) := if e : ∃ g, good h g then e.choose else 0
  have near := flights.and ((reg.eventually (by simp)).and (hτ.eventually (by simp)))
  obtain ⟨U,hsub,hopen,ha⟩ := mem_nhds_iff.mp near
  have data (h : ℝ) (hh : h ∈ U) : good h (γ h) := by
    obtain ⟨existsFlight,_⟩ := hsub hh
    simpa only [γ, dite_eq_left existsFlight] using existsFlight.choose_spec
  have loc := data a ha
  obtain ⟨fl,hyp⟩ := floquet_of_axisReturn hP hopen
    (fun h hh => (hsub hh).2.1.continuousAt.continuousWithinAt)
    (fun h hh => (hsub hh).2.2.continuousAt.continuousWithinAt) γ
    (fun h hh => (data h hh).1) (fun h hh => (data h hh).2.1)
    (fun h hh => (data h hh).2.2.1) (fun h hh => (data h hh).2.2.2) ha fix
  have regular : fieldValue X (γ a 0) ≠ 0 := by
    have positive := axis_mem_upper.mp (loc.2.1 ▸ loc.2.2.2.starts)
    intro e
    have ex := congrFun e 0
    simp [X,loc.2.1,hP,positive.ne'] at ex
  have closed : γ a (τ a) = γ a 0 := loc.2.2.1.trans (by rw [fix,loc.2.1])
  have first := loc.2.2.2
  obtain ⟨β,per,ag,im⟩ := periodicSolution_of_closedFlight first.positive loc.1 closed regular
  have time : τ a = tr a + tl a := by simp [τ,fix]
  refine ⟨β, time ▸ per, (ag ⟨le_rfl,first.positive.le⟩).trans loc.2.1, ?_, ?_, ?_⟩
  · rw [im]
    ext z
    constructor
    · rintro ⟨image,sec⟩
      exact (first.eq_start_of_mem_image closed sec image).trans loc.2.1
    · rintro rfl
      rw [← loc.2.1]
      exact ⟨mem_image_of_mem _ ⟨le_rfl,first.positive.le⟩,first.starts⟩
  · rw [← time, ← ratio, fl]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le first.positive.le]
    exact fun t ht => congrArg _ (ag ht)
  · intro ne
    rw [im]
    exact hyp (by rw [ratio]; exact fun e => ne ((div_eq_one_iff_eq dm).mp e))

end SparseLienard
