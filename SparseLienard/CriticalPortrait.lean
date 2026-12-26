module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SparseCriticalCount
public import SparseLienard.OldArcContinuation

@[expose] public section

/-! Ordered sparse critical portraits, continuation at bounded radii, and
a positivity criterion for a coercive radial polynomial. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology

structure CriticalPortrait (P : ℝ[X]) (N : ℕ) where
  radius : Fin N → ℝ
  ordered : StrictMono radius
  positive : ∀ i, 0<radius i
  critical : ∀ i, P.derivative.eval (radius i)=0
  simple : ∀ i, P.derivative.derivative.eval (radius i)≠0
  height_pos : ∀ i, 0<P.eval (radius i)
  terms : P.support.card≤N+1

/-- Transport an ordered critical portrait along an exact polynomial identity. -/
def CriticalPortrait.changePolynomial {E F : ℝ[X]} {N : ℕ} (O : CriticalPortrait E N) (eq : E=F) : CriticalPortrait F N where
  radius := O.radius
  ordered := O.ordered
  positive := O.positive
  critical i := by simpa only [← eq] using O.critical i
  simple i := by simpa only [← eq] using O.simple i
  height_pos i := by simpa only [← eq] using O.height_pos i
  terms := by simpa only [← eq] using O.terms

@[simp] theorem CriticalPortrait.changePolynomial_radius {E F : ℝ[X]} {N : ℕ} (O : CriticalPortrait E N) (eq : E=F) :
    (O.changePolynomial eq).radius=O.radius := rfl

theorem CriticalPortrait.exhausts {P : ℝ[X]} {N : ℕ} (D : CriticalPortrait P N) (nz : P.derivative≠0) :
    P.derivative.roots.countP (0<·)=N ∧ ∀ x>0, P.derivative.eval x=0 ↔ ∃ i, D.radius i=x :=
  sparse_critical_exhaustion nz D.terms D.radius D.ordered.injective (fun i => ⟨D.positive i,D.critical i⟩)

def monomialPortrait (a : ℝ) (d : ℕ) : CriticalPortrait (C a*X^d) 0 where
  radius := Fin.elim0
  ordered := fun i => i.elim0
  positive := fun i => i.elim0
  critical := fun i => i.elim0
  simple := fun i => i.elim0
  height_pos := fun i => i.elim0
  terms := card_support_C_mul_X_pow_le_one

theorem add_monomial_card_le (P : ℝ[X]) (a : ℝ) (d : ℕ) :
    (P+C a*X^d).support.card≤P.support.card+1 :=
  (Finset.card_le_card support_add).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left card_support_C_mul_X_pow_le_one _))

theorem strictMono_snoc_of_forall_lt {N : ℕ} {v : Fin N → ℝ} (ord : StrictMono v)
    {x : ℝ} (top : ∀ i, v i<x) : StrictMono (Fin.snoc v x) := by
  intro i j hij
  by_cases last : i=Fin.last N
  · exact False.elim ((Fin.le_last _).not_gt (last ▸ hij))
  obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last last
  by_cases last : j=Fin.last N
  · subst j; simpa using top i
  obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last last
  simpa using ord (Fin.castSucc_lt_castSucc_iff.mp hij)

structure ContinuedCritical (W : ℝ → ℝ[X]) (E : ℝ[X]) (r : ℝ) where
  point : ℝ → ℝ
  radius_limit : Tendsto point atTop (𝓝 r)
  height_limit : Tendsto (fun S => (W S).eval (point S)) atTop (𝓝 (E.eval r))
  critical : ∀ᶠ S in atTop, (W S).derivative.eval (point S)=0 ∧
    0<(W S).derivative.derivative.eval (point S)*E.derivative.derivative.eval r

theorem continued_critical_of_perturbation {E U V : ℝ[X]} {z : ℝ → ℝ × ℝ}
    (lim : Tendsto z atTop (𝓝 0)) {r : ℝ} (root : E.derivative.eval r=0) (nz : E.derivative.derivative.eval r≠0) :
    Nonempty (ContinuedCritical (fun S => perturbedPolynomial E U V (z S)) E r) := by
  obtain ⟨M⟩ := moving_level_exists E.derivative U.derivative V.derivative (h := fun _ => 0) contDiffAt_const root nz
  let p := fun S => M.point (z S)
  have pl : Tendsto p atTop (𝓝 r) := by simpa only [p,Function.comp_def,M.initial] using M.smooth.continuousAt.tendsto.comp lim
  have val (B U V : ℝ[X]) : Tendsto (fun S => (perturbedPolynomial B U V (z S)).eval (p S)) atTop (𝓝 (B.eval r)) := by
    have hl := (perturbedProfile_smooth B U V).continuous.continuousAt.tendsto.comp (lim.prodMk_nhds pl)
    simpa only [Function.comp_def,perturbedPolynomial_eval,perturbedProfile,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] using hl
  have curvature := ((val E.derivative.derivative U.derivative.derivative V.derivative.derivative).mul_const
    (E.derivative.derivative.eval r)).eventually_const_lt (mul_self_pos.mpr nz)
  refine ⟨⟨p,pl,val E U V,?_⟩⟩
  filter_upwards [lim.eventually M.hits,curvature] with S h c
  simpa only [perturbedPolynomial_derivative,perturbedPolynomial_eval,p] using And.intro h c

/-- A coercive polynomial vanishing on the axis and strictly positive
at every positive critical radius is positive throughout the open ray. -/
theorem positive_of_positive_critical_values {P : ℝ[X]} (axis : P.eval 0=0)
    (top : Tendsto P.eval atTop atTop) (values : ∀ x>0, P.derivative.eval x=0 → 0<P.eval x) :
    ∀ x>0, 0<P.eval x := by
  have nonneg (x : ℝ) (xp : 0≤x) : 0≤P.eval x := by
    by_contra! neg
    obtain ⟨A,xA,upper⟩ := ((eventually_gt_atTop x).and (top.eventually_gt_atTop 0)).exists
    obtain ⟨v,hv,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (xp.trans xA.le)) P.continuous.continuousOn
    have low := (least (show x∈Icc 0 A from ⟨xp,xA.le⟩)).trans_lt neg
    have v0 : 0<v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
    have vA : v<A := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
    have root := (P.hasDerivAt v).deriv.symm.trans (least.isLocalMin (Icc_mem_nhds v0 vA)).deriv_eq_zero
    exact (values v v0 root).asymm low
  intro x xp
  apply lt_of_le_of_ne (nonneg x xp.le)
  intro eq
  have least : IsMinOn P.eval (Ici 0) x := fun y hy => eq.ge.trans (nonneg y hy)
  have root := (P.hasDerivAt x).deriv.symm.trans (least.isLocalMin (Ici_mem_nhds xp)).deriv_eq_zero
  exact (values x xp root).ne eq

end SparseLienard
