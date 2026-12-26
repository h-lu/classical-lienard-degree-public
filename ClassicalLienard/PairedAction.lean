module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MovingPair
import all SparseLienard.MovingDescentAction

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
open private primitive_sub from SparseLienard.MovingDescentAction
set_option maxHeartbeats 650000

private theorem eval_limit {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : A → ℝ[X]}
    (Fsm : SmoothPoly F) {f : Filter ι} {v : ι → A} {v₀ : A} (vl : Tendsto v f (𝓝 v₀))
    {x : ι → ℝ} {p : ℝ} (xl : Tendsto x f (𝓝 p)) :
    Tendsto (fun i => (F (v i)).eval (x i)) f (𝓝 ((F v₀).eval p)) :=
  by
    let ev := fun z : A×ℝ => (F z.1).eval z.2
    have cc : ContinuousAt ev (v₀,p) := Fsm.eval.continuous.continuousAt
    have arg : Tendsto (fun i => (v i,x i)) f (𝓝 (v₀,p)) := vl.prodMk_nhds xl
    exact cc.tendsto.comp arg

/-- First variation between two actions with a common moving background.
Only the signed polynomial difference is divided by its small parameter.
The background and the endpoint levels may change at independent rates. -/
theorem moving_action_difference {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F J : A → ℝ[X]} (fs : SmoothPoly F) (js : SmoothPoly J) {l : Filter ι}
    {v : ι → A} {v₀ : A} (vl : Tendsto v l (𝓝 v₀)) {t p q x y e : ι → ℝ} {p₀ z₀ : ℝ}
    (tl : Tendsto t l (𝓝 0)) (tn : ∀ᶠ i in l, t i≠0)
    (pl : Tendsto p l (𝓝 p₀)) (ql : Tendsto q l (𝓝 p₀)) (xl : Tendsto x l (𝓝 z₀)) (yl : Tendsto y l (𝓝 z₀))
    (flat : Tendsto e l (𝓝 0))
    (critical : ∀ᶠ i in l, (F (v i)).derivative.eval (p i)-(F (v i)).derivative.eval (q i)= -t i*(J (v i)).derivative.eval (p i))
    (level : ∀ᶠ i in l, (F (v i)).eval (x i)-(F (v i)).eval (y i)=t i*(e i-(J (v i)).eval (x i)))
    (simple : (F v₀).derivative.derivative.eval p₀≠0) (regular : (F v₀).derivative.eval z₀≠0)
    (crest : (F v₀).derivative.divX.eval p₀=0)
    (baseSlope : ∀ s, (F v₀).derivative.eval s=s*(F v₀).derivative.divX.eval s)
    (jetSlope : ∀ s, (J v₀).derivative.eval s=s*(J v₀).derivative.divX.eval s) :
    let g := fun a => (F a).derivative.divX
    let k := fun a => (J a).derivative.divX
    Tendsto (fun i => (slopeIntegral (g (v i)+C (t i)*k (v i)) (g (v i)+C (t i)*k (v i)) (p i) (x i)-
      slopeIntegral (g (v i)) (g (v i)) (q i) (y i))/t i) l
      (𝓝 (radialVariation (g v₀) (J v₀) z₀-radialVariation (g v₀) (J v₀) p₀)) := by
  intro g k
  let obs := fun i => slopeIntegral (g (v i)) (g (v i)) 0
  let dObs := fun i x => x*(g (v i)).eval x*(g (v i)).eval x
  have od (i : ι) (x : ℝ) : HasDerivAt (obs i) (dObs i x) x := slopeIntegral_hasDerivAt _ _
  have derivO {z : ι → ℝ} {a : ℝ} (lim : Tendsto z l (𝓝 a)) :
      Tendsto (fun i => dObs i (z i)) l (𝓝 (a*(g v₀).eval a*(g v₀).eval a)) := by
    have slope := eval_limit fs.derivPoly.divXPoly vl lim
    exact (lim.mul slope).mul slope
  have jAt := eval_limit js.derivPoly vl pl
  have lev := eval_limit js vl xl
  have lp := moving_pair_observable (t:=t) (a:=fun i => -(J (v i)).derivative.eval (p i))
    (fun i => (F (v i)).derivative.eval) (fun i => (F (v i)).derivative.derivative.eval) obs dObs
    (fun i s => (F (v i)).derivative.hasDerivAt s) od simple pl ql jAt.neg
    (fun z hz => eval_limit fs.derivPoly.derivPoly vl hz) (fun z hz => derivO hz) tn
    (critical.mono (fun i h => by rw [h]; ring))
  have lz := moving_pair_observable (t:=t) (fun i => (F (v i)).eval) (fun i => (F (v i)).derivative.eval)
    obs dObs (fun i s => (F (v i)).hasDerivAt s) od regular xl yl (flat.sub lev)
    (fun z hz => eval_limit fs.derivPoly vl hz) (fun z hz => derivO hz) tn level
  have cross := fs.derivPoly.divXPoly.slopeIntegral_limit js.derivPoly.divXPoly vl pl xl
  have quad := js.derivPoly.divXPoly.slopeIntegral_limit js.derivPoly.divXPoly vl pl xl
  have sum := (((lz.sub lp).add (cross.const_mul 2)).add (tl.mul quad))
  have atZ : z₀*(g v₀).eval z₀*(g v₀).eval z₀*(0-(J v₀).eval z₀)/(F v₀).derivative.eval z₀=
      -(g v₀).eval z₀*(J v₀).eval z₀ := by
    rw [baseSlope] at regular ⊢
    change z₀*(g v₀).eval z₀≠0 at regular
    change _/(z₀*(g v₀).eval z₀)=_
    field_simp [left_ne_zero_of_mul regular,right_ne_zero_of_mul regular]; ring
  change (g v₀).eval p₀=0 at crest
  simp only [atZ,crest,mul_zero,zero_mul,zero_div,sub_zero,add_zero] at sum
  have form := slopeIntegral_variation (g:=g v₀) jetSlope p₀ z₀
  change 2*slopeIntegral (g v₀) (k v₀) p₀ z₀=_ at form
  change Tendsto _ l (𝓝 (-(g v₀).eval z₀*(J v₀).eval z₀+2*slopeIntegral (g v₀) (k v₀) p₀ z₀)) at sum
  rw [form,crest] at sum
  convert sum.congr' _ using 2
  · ring
  · filter_upwards [tn] with i nz
    simp only [obs,slopeIntegral_expand]
    rw [primitive_sub (g (v i)) (g (v i)) (p i) (x i),primitive_sub (g (v i)) (g (v i)) (q i) (y i)]
    field_simp; ring

end ClassicalLienard.Cap

