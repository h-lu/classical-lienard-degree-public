module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FirstCrossingWindow
public import SparseLienard.VariationIntegral

@[expose] public section

/-! Selection and differentiation of the capped suffix on a rising
interval, an interval skipped to a later minimum, or a capped tail. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

/-- Values at the base and first variations of the selected physical envelope. -/
structure CapGerm (F : ℝ → ℝ → ℝ) (x value response : ℝ) : Prop where
  value_eq : F 0 x=value
  derivative : HasDerivAt (fun t => F t x) response 0

theorem capGerm_of_minimum {E Q R : ℝ[X]} {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0)
    {h A x v : ℝ} (hv : v∈Icc x A) (unique : ∀ y∈Icc x A, y≠v → E.eval v<E.eval y)
    (low : E.eval v<h) :
    CapGerm (fun t => profileCap E Q R (t,s t) h A) x (E.eval v) (Q.eval v) := by
  have le (y : ℝ) (hy : y∈Icc x A) : E.eval v≤E.eval y := by
    rcases eq_or_ne y v with rfl|ne
    · rfl
    · exact (unique y hy ne).le
  have d := hasDerivAt_profileCap (Q := Q) (R := R) hv le
    (fun y hy eq => by by_contra ne; exact (unique y hy ne).ne' eq) low.ne sd sz
  obtain ⟨u,hu,eq,best⟩ := suffixMin_attained (hv.1.trans hv.2) E.continuous.continuousOn
  refine ⟨?_,by simpa [low] using d⟩
  simp only [sz,show ((0:ℝ),0)=(0:ℝ×ℝ) from rfl,profileCap_zero,← eq,le_antisymm (best _ hv) (le _ hu),min_eq_right low.le]

theorem capGerm_of_above {E Q R : ℝ[X]} {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0)
    {h A x : ℝ} (xa : x≤A) (above : ∀ y∈Icc x A, h<E.eval y) :
    CapGerm (fun t => profileCap E Q R (t,s t) h A) x h 0 := by
  have small : Tendsto (fun t : ℝ => (t,s t)) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun t : ℝ => (id t,s t)) (𝓝 0) (𝓝 ((0:ℝ),0))
    simpa only [sz] using ((tendsto_id (x := 𝓝 (0:ℝ))).prodMk_nhds sd.continuousAt.tendsto)
  have same : ∀ᶠ t in 𝓝 0, profileCap E Q R (t,s t) h A x=h := by
    filter_upwards [small.eventually ((perturbed_compact_comparison (Q := Q) (R := R) isCompact_Icc (h := h)).2 above)] with t tall
    have cont := (E.continuous.add (Q.continuous.const_mul t)).add (R.continuous.const_mul (s t))
    obtain ⟨u,hu,eq,_⟩ := suffixMin_attained (q := perturbedProfile E Q R (t,s t)) xa cont.continuousOn
    exact min_eq_left ((tall u hu).le.trans_eq eq)
  exact ⟨same.self_of_nhds,(hasDerivAt_const (0:ℝ) h).congr_of_eventuallyEq same⟩

theorem capGerm_on_rise {E Q R : ℝ[X]} {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0)
    {u a h A x : ℝ} (rise : StrictMonoOn E.eval (Icc u a)) (aA : a≤A) (low : E.eval a≤h)
    (higher : ∀ y∈Ioc a A, E.eval a≤E.eval y) (ux : u≤x) (xa : x<a) :
    CapGerm (fun t => profileCap E Q R (t,s t) h A) x (E.eval x) (Q.eval x) := by
  have xm := (show x∈Icc u a from ⟨ux,xa.le⟩)
  have below := rise xm (right_mem_Icc.mpr (ux.trans xa.le)) xa
  apply capGerm_of_minimum sd sz (show x∈Icc x A from ⟨le_rfl,xa.le.trans aA⟩) _ (below.trans_le low)
  intro y hy ne
  rcases le_or_gt y a with inRise|past
  · exact rise xm ⟨ux.trans hy.1,inRise⟩ (lt_of_le_of_ne hy.1 ne.symm)
  · exact below.trans_le (higher y ⟨past,hy.2⟩)

theorem capGerm_on_skipped {E Q R : ℝ[X]} {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0)
    {a c h A x : ℝ} (cA : c≤A) (low : E.eval c<h) (inter : ∀ y∈Ioo a c, E.eval c<E.eval y)
    (after : ∀ y∈Ioc c A, E.eval c<E.eval y) (ax : a<x) (xc : x≤c) :
    CapGerm (fun t => profileCap E Q R (t,s t) h A) x (E.eval c) (Q.eval c) := by
  apply capGerm_of_minimum sd sz (show c∈Icc x A from ⟨xc,cA⟩) _ low
  intro y hy ne
  rcases lt_or_gt_of_ne ne with small|large
  · exact inter _ ⟨ax.trans_le hy.1,small⟩
  · exact after _ ⟨large,hy.2⟩

/-- The interior integral and the pointwise derivative data needed for
differentiation under the integral. Finite joins may have a tied minimum. -/
structure CapArc (F : ℝ → ℝ → ℝ) (g k : ℝ[X]) (a b cost : ℝ) : Prop extends
    VariationIntegral (fun x => deriv (fun t => F t x) 0) (F 0) g k a b cost where
  regular : ∀ᵐ x ∂volume, x∈Ioo a b → DifferentiableAt ℝ (fun t => F t x) 0

theorem CapArc.join {F : ℝ → ℝ → ℝ} {g k : ℝ[X]} {a b c u v : ℝ}
    (l : CapArc F g k a b u) (r : CapArc F g k b c v) : CapArc F g k a c (u+v) := by
  refine ⟨l.toVariationIntegral.append r.toVariationIntegral,?_⟩
  filter_upwards [l.regular,r.regular,volume.ae_ne b] with x left right ne
  intro hx
  exact (lt_or_gt_of_ne ne).elim (fun lt => left ⟨hx.1,lt⟩) (fun lt => right ⟨lt,hx.2⟩)

theorem CapArc.flat {F : ℝ → ℝ → ℝ} (g k : ℝ[X]) {a b u v : ℝ} (ab : a≤b)
    (germ : ∀ x∈Ioo a b, CapGerm F x v u) :
    CapArc F g k a b (u*(g.eval b-g.eval a)+v*(k.eval b-k.eval a)) :=
  ⟨VariationIntegral.flat g k ab (fun x hx => ⟨(germ x hx).derivative.deriv,(germ x hx).value_eq⟩),
    .of_forall fun x hx => (germ x hx).derivative.differentiableAt⟩

theorem CapArc.rise {F : ℝ → ℝ → ℝ} {E Q g k : ℝ[X]} {a b : ℝ} (ab : a≤b)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    (germ : ∀ x∈Ioo a b, CapGerm F x (E.eval x) (Q.eval x)) :
    CapArc F g k a b (E.eval b*k.eval b-E.eval a*k.eval a-(radialVariation g Q b-radialVariation g Q a)) :=
  ⟨VariationIntegral.rise ab gd kd (fun x hx => ⟨(germ x hx).derivative.deriv,(germ x hx).value_eq⟩),
    .of_forall fun x hx => (germ x hx).derivative.differentiableAt⟩

theorem CapArc.prefix_derivative {E Q R g k w : ℝ[X]} {d A h cost : ℝ} (dp : 0≤d) (dA : d≤A)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) {e₀ q₀ e₁ q₁ : ℝ}
    (arc : CapArc (fun t => profileCap E Q R (t,s t) h A) g k 0 d cost)
    (start : CapGerm (fun t => profileCap E Q R (t,s t) h A) 0 e₀ q₀)
    (finish : CapGerm (fun t => profileCap E Q R (t,s t) h A) d e₁ q₁) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A) (perturbedPolynomial g k w (t,s t)) d)
      (q₁*g.eval d-q₀*g.eval 0+e₁*k.eval d-e₀*k.eval 0-cost) 0 := by
  let F := fun t => profileCap E Q R (t,s t) h A
  let χ := fun x => deriv (fun t => F t x) 0
  have interiorDer : ∀ᵐ x ∂volume.restrict (Ioc 0 d), HasDerivAt (fun t => F t x) (χ x) 0 := by
    filter_upwards [ae_restrict_of_ae arc.regular,ae_restrict_of_ae (volume.ae_ne d),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := d))] with x reg ne hx
    exact (reg ⟨hx.1,lt_of_le_of_ne hx.2 ne⟩).hasDerivAt
  have d0 : χ 0=q₀ := start.derivative.deriv
  have d1 : χ d=q₁ := finish.derivative.deriv
  have var := profileCap_prefix_variation (χ := χ) g k w dp dA sd sz (d1 ▸ finish.derivative) (d0 ▸ start.derivative) interiorDer
  apply var.congr_deriv
  have total := arc.toVariationIntegral.weighted
  change inwardWeightedAction χ g d+inwardWeightedAction (F 0) k d=
    χ d*g.eval d-χ 0*g.eval 0+F 0 d*k.eval d-F 0 0*k.eval 0-cost at total
  have f0 : F 0 0=e₀ := start.value_eq
  have f1 : F 0 d=e₁ := finish.value_eq
  rw [d0,d1,f0,f1] at total
  simpa only [F,sz,show ((0:ℝ),0)=(0:ℝ×ℝ) from rfl] using total

end SparseLienard
