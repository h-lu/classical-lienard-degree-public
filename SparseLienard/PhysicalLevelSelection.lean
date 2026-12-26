module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ParametricMarkedLaunch

@[expose] public section

/-! Single-valued physical launches on a fixed regular descending cut. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential markedLaunch
set_option maxHeartbeats 600000

def DescendsOn (P : ℝ[X]) (σ l r : ℝ) := ∀ x∈Icc l r, σ*P.derivative.eval (σ*x)<0

theorem DescendsOn.strictAntiOn {P : ℝ[X]} {σ l r : ℝ} (h : DescendsOn P σ l r) :
    StrictAntiOn (fun x => P.eval (σ*x)) (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  rw [interior_Icc]; intro x hx
  have der := (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ)
  change deriv (fun x : ℝ => P.eval (σ*x)) x<0
  rw [show deriv (fun x : ℝ => P.eval (σ*x)) x=P.derivative.eval (σ*x)*σ by simpa only [mul_one,Function.comp_def] using der.deriv,mul_comm]
  exact h x ⟨hx.1.le,hx.2.le⟩

def levelRadius (P : ℝ[X]) (σ l r k : ℝ) := open Classical in
  if ex : ∃ x∈Ioo l r, P.eval (σ*x)=k then ex.choose else 0

theorem levelRadius_eq {P : ℝ[X]} {σ l r k z : ℝ} (desc : DescendsOn P σ l r)
    (hz : z∈Ioo l r) (eq : P.eval (σ*z)=k) : levelRadius P σ l r k=z := by
  classical
  have ex : ∃ x∈Ioo l r, P.eval (σ*x)=k := ⟨z,hz,eq⟩
  rw [levelRadius,dite_eq_left ex]
  exact desc.strictAntiOn.injOn (Ioo_subset_Icc_self ex.choose_spec.1) (Ioo_subset_Icc_self hz) (ex.choose_spec.2.trans eq.symm)

def upperAtLevel (P : ℝ[X]) (ε σ l r k : ℝ) := markedLaunch P ε σ (levelRadius P σ l r k)

theorem DescendingMark.upperAtLevel_eq {P ε σ H z l r k} (S : DescendingMark P ε σ H z)
    (unit : σ*σ=1) (desc : DescendsOn P σ l r) (hz : z∈Ioo l r) (level : S.flight.path S.time 1=k) :
    upperAtLevel P ε σ l r k=S.upper := by
  rw [upperAtLevel,levelRadius_eq desc hz (S.turning.symm.trans level)]
  exact S.markedLaunch_eq unit

/-- The regular radial inverse has a smooth continuation at the reference
parameter. On the set of descending profiles it agrees with the selected
physical radius, including at boundary parameters of a closed box. -/
theorem upperAtLevel_continuousWithinAt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {P : A → ℝ[X]} (ev : ContDiff ℝ ∞ (fun z : A × ℝ => (P z.1).eval z.2)) (zero : ∀ a, (P a).eval 0=0)
    {ε σ l r k z H : ℝ} (ep : 0<ε) (unit : σ*σ=1) {K : Set A} {p : A} (inside : p∈K)
    (desc : ∀ a∈K, DescendsOn (P a) σ l r) (S : DescendingMark (P p) ε σ H z) (hz : z∈Ioo l r)
    (hit : S.flight.path S.time 1=k) :
    ContinuousWithinAt (fun a => upperAtLevel (P a) ε σ l r k) K p := by
  let f := fun y : A × ℝ => (P y.1).eval (σ*y.2)-k
  have into : ContDiff ℝ 1 (fun y : A × ℝ => (y.1,σ*y.2)) := by fun_prop
  have sm : ContDiff ℝ 1 f := ((ev.of_le (by simp : (1:ℕ∞ω)≤∞)).comp into).sub contDiff_const
  have eq : f (p,z)=0 := sub_eq_zero.mpr (S.turning.symm.trans hit)
  have derivative := (((P p).hasDerivAt (σ*z)).comp z ((hasDerivAt_id z).const_mul σ)).sub_const k
  have dr : HasDerivAt (fun x => f (p,x)) (σ*(P p).derivative.eval (σ*z)) z := by
    simpa only [f,mul_one,one_mul,Function.comp_def,mul_comm σ] using derivative
  obtain ⟨ϕ,base,ds,level,_⟩ := regular_scalar_level_at sm.contDiffAt eq dr (desc p inside z (Ioo_subset_Icc_self hz)).ne
  have radius : turnRadius (P p) ε σ S.upper=ϕ p := S.radius.trans base.symm
  have actual := S.flight.smooth_markedLaunch ev ep unit zero ds radius
  have stays : ∀ᶠ a in 𝓝 p, ϕ a∈Ioo l r := ds.continuousAt (isOpen_Ioo.mem_nhds (base ▸ hz : ϕ p∈Ioo l r))
  apply actual.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem _ inside
  filter_upwards [self_mem_nhdsWithin,level.filter_mono nhdsWithin_le_nhds,
    stays.filter_mono nhdsWithin_le_nhds]
    with a ha val loc
  rw [upperAtLevel,levelRadius_eq (desc a ha) loc (sub_eq_zero.mp val)]

end SparseLienard
