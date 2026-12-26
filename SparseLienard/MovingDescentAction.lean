module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingLevelSecant
public import SparseLienard.SmoothPolynomialFamily

@[expose] public section

/-! First variation between a moving critical point and a regular descending
level. Parameter paths may have arbitrary first-order-flat remainders. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

def slopeIntegral (g k : ℝ[X]) (a b : ℝ) := ∫ x in a..b, x*g.eval x*k.eval x

private theorem primitive_sub (g k : ℝ[X]) (a b : ℝ) :
    slopeIntegral g k a b=slopeIntegral g k 0 b-slopeIntegral g k 0 a := by
  have c := (continuous_id.mul g.continuous).mul k.continuous
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable 0 a) (c.intervalIntegrable a b))

theorem slopeIntegral_hasDerivAt (g : ℝ[X]) (x : ℝ) :
    HasDerivAt (slopeIntegral g g 0) (x*g.eval x*g.eval x) x := by
  have c := (continuous_id.mul g.continuous).mul g.continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem slopeIntegral_expand (g k : ℝ[X]) (t a b : ℝ) :
    slopeIntegral (g+C t*k) (g+C t*k) a b=slopeIntegral g g a b+
      2*t*slopeIntegral g k a b+t^2*slopeIntegral k k a b := by
  have integ (p q : ℝ[X]) : IntervalIntegrable (fun x : ℝ => x*p.eval x*q.eval x) volume a b := ((continuous_id.mul p.continuous).mul q.continuous).intervalIntegrable (μ := volume) a b
  unfold slopeIntegral
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (integ g g) ((integ g k).const_mul (2*t)),
    ← intervalIntegral.integral_add ((integ g g).add ((integ g k).const_mul (2*t))) ((integ k k).const_mul (t^2))]
  apply intervalIntegral.integral_congr; intro x _
  simp only [eval_add,eval_C_mul]; ring

theorem slopeIntegral_variation {g k Q : ℝ[X]} (slope : ∀ x, Q.derivative.eval x=x*k.eval x) (a b : ℝ) :
    2*slopeIntegral g k a b=radialVariation g Q b-radialVariation g Q a+g.eval b*Q.eval b-g.eval a*Q.eval a := by
  let f := g*Q.derivative-g.derivative*Q
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => (g*Q).hasDerivAt x)
    ((g*Q).derivative.continuous.intervalIntegrable _ _)
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f.continuous.intervalIntegrable 0 a) (f.continuous.intervalIntegrable a b)
  have add := intervalIntegral.integral_add (μ := volume) (f.continuous.intervalIntegrable a b)
    ((g*Q).derivative.continuous.intervalIntegrable a b)
  have eq : (∫ x in a..b, f.eval x+(g*Q).derivative.eval x)=2*slopeIntegral g k a b := by
    rw [slopeIntegral,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    simp only [f,derivative_mul,eval_add,eval_sub,eval_mul,slope]; ring
  simp only [eval_mul] at d
  change 2*slopeIntegral g k a b=(∫ x in (0:ℝ)..b, f.eval x)-(∫ x in (0:ℝ)..a, f.eval x)+_-_
  linarith only [d,add,split,eq]

theorem SmoothPoly.slopeIntegral_limit {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J K : A → ℝ[X]} (j : SmoothPoly J) (k : SmoothPoly K) {l : Filter ι} {v : ι → A} {v₀ : A}
    {p z : ι → ℝ} {p₀ z₀ : ℝ} (vl : Tendsto v l (𝓝 v₀)) (pl : Tendsto p l (𝓝 p₀))
    (zl : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => slopeIntegral (J (v i)) (K (v i)) (p i) (z i)) l
      (𝓝 (slopeIntegral (J v₀) (K v₀) p₀ z₀)) := by
  have s := ((SmoothPoly.fixed X).prod j |>.prod k).movingIntegral.continuous
  have lim := (s.continuousAt.tendsto.comp (vl.prodMk_nhds zl)).sub (s.continuousAt.tendsto.comp (vl.prodMk_nhds pl))
  have point : (fun i => slopeIntegral (J (v i)) (K (v i)) (p i) (z i))=
      (fun i => slopeIntegral (J (v i)) (K (v i)) 0 (z i)-slopeIntegral (J (v i)) (K (v i)) 0 (p i)) :=
    funext (fun i => primitive_sub ..)
  rw [point,primitive_sub (J v₀) (K v₀)]
  simpa only [Function.comp_apply,eval_mul,eval_X,slopeIntegral,Pi.sub_apply] using lim

/-- If the endpoints converge to their indicated regular branches, the
moving action has the paper's exact first variation. No differentiability
of the parameter sequence or of the selected endpoints is required. -/
theorem moving_descent_action_limit {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A → ℝ[X]} (js : SmoothPoly J) {E g : ℝ[X]} (baseSlope : ∀ x, E.derivative.eval x=x*g.eval x)
    {l : Filter ι} {v : ι → A} {v₀ : A} (vl : Tendsto v l (𝓝 v₀))
    {p z t level : ι → ℝ} {p₀ z₀ : ℝ} (pl : Tendsto p l (𝓝 p₀)) (zl : Tendsto z l (𝓝 z₀))
    (tl : Tendsto t l (𝓝 0)) (tn : ∀ᶠ i in l, t i≠0) (flat : Tendsto level l (𝓝 0))
    (crest : g.eval p₀=0) (simple : E.derivative.derivative.eval p₀≠0) (zero : E.eval z₀=0)
    (regular : E.derivative.eval z₀≠0) (slope : ∀ x, (J v₀).derivative.eval x=x*(J v₀).derivative.divX.eval x)
    (critical : ∀ i, E.derivative.eval (p i)+t i*(J (v i)).derivative.eval (p i)=0)
    (landing : ∀ i, E.eval (z i)+t i*(J (v i)).eval (z i)=t i*level i) :
    Tendsto (fun i => (slopeIntegral (g+C (t i)*(J (v i)).derivative.divX)
      (g+C (t i)*(J (v i)).derivative.divX) (p i) (z i)-slopeIntegral g g p₀ z₀)/t i) l
      (𝓝 (radialVariation g (J v₀) z₀-radialVariation g (J v₀) p₀)) := by
  let k := fun a => (J a).derivative.divX
  have jl := js.eval.continuous.continuousAt.tendsto.comp (vl.prodMk_nhds zl)
  have dj := js.derivPoly.eval.continuous.continuousAt.tendsto.comp (vl.prodMk_nhds pl)
  have lp := moving_level_observable (E.derivative.hasDerivAt p₀) (slopeIntegral_hasDerivAt g p₀) simple pl dj.neg tn
    (.of_forall (fun i => by simp only [baseSlope p₀,crest,mul_zero,sub_zero,Function.comp_apply,mul_neg]
                             linarith only [critical i]))
  have lz := moving_level_observable (E.hasDerivAt z₀) (slopeIntegral_hasDerivAt g z₀) regular zl (flat.sub jl) tn
    (.of_forall (fun i => by simp only [zero,sub_zero,Function.comp_apply,mul_sub]
                             linarith only [landing i]))
  have cross := (SmoothPoly.fixed g).slopeIntegral_limit js.derivPoly.divXPoly vl pl zl
  have quad := js.derivPoly.divXPoly.slopeIntegral_limit js.derivPoly.divXPoly vl pl zl
  have sum := (((lz.sub lp).add (cross.const_mul 2)).add (tl.mul quad))
  have reg := baseSlope z₀
  have gn : z₀*g.eval z₀≠0 := reg ▸ regular
  have atZ : z₀*g.eval z₀*g.eval z₀*(0-(J v₀).eval z₀)/E.derivative.eval z₀= -g.eval z₀*(J v₀).eval z₀ := by
    rw [reg]; field_simp [left_ne_zero_of_mul gn,right_ne_zero_of_mul gn]; ring
  simp only [atZ,crest,mul_zero,zero_mul,zero_div,sub_zero,add_zero,slopeIntegral_variation slope] at sum
  convert sum.congr' _ using 2
  · ring
  · filter_upwards [tn] with i nz
    simp only [slopeIntegral_expand]
    rw [primitive_sub g g (p i) (z i),primitive_sub g g p₀ z₀]
    field_simp
    ring

end SparseLienard
