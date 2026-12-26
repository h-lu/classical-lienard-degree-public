module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingDescentAction
public import SparseLienard.CompactCrestGeometry

public section

/-! Uniform first variation of a moving crest-to-level action on a compact
parameter set. The endpoints are identified by maximality and the unique
limiting descending level. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 650000

theorem SmoothPoly.radialVariation_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A → ℝ[X]} (js : SmoothPoly J) (g : ℝ[X]) (r : ℝ) :
    Continuous (fun w => radialVariation g (J w) r) := by
  let op := fun Q : ℝ[X] => g*Q.derivative-g.derivative*Q
  have smooth := js.transform op (fun p q => by dsimp [op]; rw [derivative_add]; ring)
    (fun c p => by dsimp [op]; rw [derivative_C_mul]; ring)
  let point := fun w : A => (w,r)
  have into : Continuous point := continuous_id.prodMk continuous_const
  have integral : Continuous (fun z : A × ℝ => ∫ x in (0:ℝ)..z.2, (op (J z.1)).eval x) := smooth.movingIntegral.continuous
  unfold radialVariation
  change Continuous ((fun z : A × ℝ => ∫ x in (0:ℝ)..z.2, (op (J z.1)).eval x) ∘ point)
  exact integral.comp into

/-- The action is evaluated on the moving polynomial. A single inverse-scale
threshold works for every parameter and every pair of endpoints that realize
the indicated crest and level. -/
theorem uniform_moving_descent_action_band {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {J : ℝ × A → ℝ[X]} (js : SmoothPoly J) {E g : ℝ[X]}
    (baseSlope : ∀ x, E.derivative.eval x=x*g.eval x) {c z₀ l r C : ℝ}
    (peak : ∀ x∈Icc 0 C, x≠c → E.eval x<E.eval c) (crest : g.eval c=0)
    (simple : E.derivative.derivative.eval c≠0) (zero : E.eval z₀=0) (regular : E.derivative.eval z₀≠0)
    (unique : ∀ x∈Icc l r, E.eval x=0 → x=z₀)
    (slope : ∀ w∈K, ∀ x, (J (0,w)).derivative.eval x=x*(J (0,w)).derivative.divX.eval x)
    {t level : ℝ → ℝ} (tl : Tendsto t atTop (𝓝 0)) (tn : ∀ᶠ R in atTop, t R≠0)
    (flat : Tendsto level atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈K, ∀ p∈Icc 0 C, ∀ z∈Icc l r,
      let Q := E+Polynomial.C (t R)*J (t R,w)
      ∀ e : ℝ, |e|≤level R → Q.eval c≤Q.eval p → Q.derivative.eval p=0 → Q.eval z=t R*e →
      |(slopeIntegral Q.derivative.divX Q.derivative.divX p z-slopeIntegral g g c z₀)/t R-
        (radialVariation g (J (0,w)) z₀-radialVariation g (J (0,w)) c)|<η := by
  have gs : E.derivative.divX=g := by
    have fact : E.derivative=X*g := by apply Polynomial.funext; intro y; simpa using baseSlope y
    rw [fact]; ext n; simp [coeff_divX]
  by_contra no
  rw [eventually_atTop] at no
  dsimp only at no
  push Not at no
  choose R large w hw p hp z hz e small greatest critical landing bad using fun n : ℕ => no (n:ℝ)
  let seq := fun n => (w n,p n,z n)
  obtain ⟨⟨w₀,p₁,z₁⟩,mem,φ,mono,conv⟩ := (compact.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
    (x := seq) (fun n => ⟨hw n,hp n,hz n⟩)
  change Tendsto (fun n => (w (φ n),p (φ n),z (φ n))) atTop (𝓝 (w₀,p₁,z₁)) at conv
  have wl : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := (continuous_fst : Continuous (Prod.fst : A × ℝ × ℝ → A)).continuousAt.tendsto.comp conv
  have pl : Tendsto (fun n => p (φ n)) atTop (𝓝 p₁) := (continuous_fst.comp continuous_snd : Continuous (fun x : A × ℝ × ℝ => x.2.1)).continuousAt.tendsto.comp conv
  have zl : Tendsto (fun n => z (φ n)) atTop (𝓝 z₁) := (continuous_snd.comp continuous_snd : Continuous (fun x : A × ℝ × ℝ => x.2.2)).continuousAt.tendsto.comp conv
  have escape := (tendsto_atTop_mono large tendsto_natCast_atTop_atTop).comp mono.tendsto_atTop
  have time := tl.comp escape
  have sh : Tendsto (fun n => (t (R (φ n)),w (φ n))) atTop (𝓝 (0,w₀)) := time.prodMk_nhds wl
  have value {x : ℕ → ℝ} {y : ℝ} (con : Tendsto x atTop (𝓝 y)) :
      Tendsto (fun n => (E+Polynomial.C (t (R (φ n)))*J (t (R (φ n)),w (φ n))).eval (x n)) atTop (𝓝 (E.eval y)) := by
    simpa only [eval_add,eval_C_mul,Function.comp_apply,zero_mul,add_zero] using
      (E.continuous.continuousAt.tendsto.comp con).add (time.mul (js.eval.continuous.continuousAt.tendsto.comp (sh.prodMk_nhds con)))
  have eqp : p₁=c := by
    by_contra ne
    exact (peak p₁ mem.2.1 ne).not_ge (le_of_tendsto_of_tendsto' (value (tendsto_const_nhds (x := c))) (value pl)
      (fun n => greatest (φ n)))
  have err : Tendsto (fun n => e (φ n)) atTop (𝓝 0) := squeeze_zero_norm (fun n => small (φ n)) (flat.comp escape)
  have land := (value zl).congr (fun n => landing (φ n))
  have zero₁ : E.eval z₁=0 := tendsto_nhds_unique land (by simpa using time.mul err)
  have eqz := unique z₁ mem.2.2 zero₁
  subst p₁; subst z₁
  have lc := moving_descent_action_limit js baseSlope sh pl zl time (escape.eventually tn)
    err crest simple zero regular (slope w₀ mem.1)
    (fun n => by simpa only [derivative_add,derivative_C_mul,eval_add,eval_C_mul,Function.comp_apply] using critical (φ n))
    (fun n => by simpa only [eval_add,eval_C_mul,Function.comp_apply] using landing (φ n))
  have back : Tendsto (fun n => ((0:ℝ),w (φ n))) atTop (𝓝 (0,w₀)) := tendsto_const_nhds.prodMk_nhds wl
  have rc := ((js.radialVariation_continuous g z₀).continuousAt.tendsto.comp back).sub
    ((js.radialVariation_continuous g c).continuousAt.tendsto.comp back)
  have diff := lc.sub rc
  rw [sub_self] at diff
  obtain ⟨n,ne⟩ := (Metric.tendsto_nhds.mp diff η ep).exists
  apply (bad (φ n)).not_gt
  simpa only [derivative_add,derivative_C_mul,divX_add,divX_C_mul,gs,Real.dist_eq,sub_zero,
    Pi.sub_apply,Function.comp_apply] using ne

theorem uniform_moving_descent_action {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {J : ℝ × A → ℝ[X]} (js : SmoothPoly J) {E g : ℝ[X]}
    (baseSlope : ∀ x, E.derivative.eval x=x*g.eval x) {c z₀ l r C : ℝ}
    (peak : ∀ x∈Icc 0 C, x≠c → E.eval x<E.eval c) (crest : g.eval c=0)
    (simple : E.derivative.derivative.eval c≠0) (zero : E.eval z₀=0) (regular : E.derivative.eval z₀≠0)
    (unique : ∀ x∈Icc l r, E.eval x=0 → x=z₀)
    (slope : ∀ w∈K, ∀ x, (J (0,w)).derivative.eval x=x*(J (0,w)).derivative.divX.eval x)
    {t level : ℝ → ℝ} (tl : Tendsto t atTop (𝓝 0)) (tn : ∀ᶠ R in atTop, t R≠0)
    (flat : Tendsto level atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈K, ∀ p∈Icc 0 C, ∀ z∈Icc l r,
      let Q := E+Polynomial.C (t R)*J (t R,w)
      Q.eval c≤Q.eval p → Q.derivative.eval p=0 → Q.eval z=t R*level R →
      |(slopeIntegral Q.derivative.divX Q.derivative.divX p z-slopeIntegral g g c z₀)/t R-
        (radialVariation g (J (0,w)) z₀-radialVariation g (J (0,w)) c)|<η := by
  filter_upwards [uniform_moving_descent_action_band compact js baseSlope peak crest simple zero regular unique slope tl tn (by simpa using flat.abs : Tendsto (fun R => |level R|) atTop (𝓝 0)) ep] with R each
  exact fun w hw p hp z hz => each w hw p hp z hz (level R) le_rfl

end SparseLienard
