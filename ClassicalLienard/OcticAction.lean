module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticLayer
import all ClassicalLienard.OcticLayer

public section

noncomputable section
namespace ClassicalLienard.Octic
open Set Filter
open scoped Topology
open private slice_smooth from ClassicalLienard.OcticLayer
attribute [local irreducible] sideProfile layer SplitCubic.action

/-- The action on a moving interval of the octic layer converges to the
difference of the two cubic primitives. This includes fold-to-landing
intervals, with their orientation. -/
theorem local_action {u v : ℝ → ℝ} {u₀ v₀ : ℝ} (s : ℝ)
    (hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 u₀)) (hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 v₀)) :
    Tendsto (fun t : ℝ => (∫ z in (1+t*u t)..(1+t*v t), ((sideProfile s t).derivative.eval z)^2/z)/(9*t^5))
      (𝓝[>] (0:ℝ)) (𝓝 (SplitCubic.action (-2+s) v₀ - SplitCubic.action (-2+s) u₀)) := by
  let B := fun t x : ℝ => (deriv (layer s t) x)^2 / max (1/2 : ℝ) (1+t*x)
  have bcont : Continuous B.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (deriv (layer s p.1) p.2)^2 / max (1/2:ℝ) (1+p.1*p.2))
    apply Continuous.div ((slice_smooth (f:=layer s) (layer_smooth s)).continuous.pow 2)
    · change Continuous (fun p : ℝ×ℝ => max (1/2 : ℝ) (1+p.1*p.2))
      fun_prop
    · intro p
      exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne'
  have prim := intervalIntegral.continuous_parametric_primitive_of_continuous (f:=B)
    (μ := MeasureTheory.volume) (a₀ := (0:ℝ)) bcont
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have at0 (x : ℝ) : (∫ z in (0:ℝ)..x, B 0 z)=SplitCubic.action (-2+s) x := by
    rw [← SplitCubic.action_integral]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [B]; rw [layer_slope_zero]
    norm_num
    ring
  have h := ((prim.tendsto (0,v₀)).comp (id0.prodMk_nhds hv)).sub
    ((prim.tendsto (0,u₀)).comp (id0.prodMk_nhds hu))
  change Tendsto (fun t : ℝ => (∫ z in (0:ℝ)..v t, B t z)-∫ z in (0:ℝ)..u t, B t z)
    _ (𝓝 ((∫ z in (0:ℝ)..v₀, B 0 z)-∫ z in (0:ℝ)..u₀, B 0 z)) at h
  rw [at0,at0] at h
  apply h.congr'
  have guard {a : ℝ → ℝ} {x : ℝ} (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 x)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), (1/2 : ℝ) < 1+t*a t := by
    exact ((tendsto_const_nhds (x:=(1:ℝ))).add (id0.mul ha)).eventually_const_lt (by norm_num)
  filter_upwards [guard hu,guard hv,self_mem_nhdsWithin] with t gu gv tp
  have pos : 0<t := tp
  have zcont : Continuous (B t) := bcont.comp (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => (t,z)))
  rw [intervalIntegral.integral_interval_sub_left (zcont.intervalIntegrable ..) (zcont.intervalIntegrable ..)]
  let f := fun z : ℝ => ((sideProfile s t).derivative.eval z)^2/z
  have scaled := intervalIntegral.smul_integral_comp_mul_add (a:=u t) (b:=v t) f t 1
  simp only [smul_eq_mul,add_comm _ (1:ℝ)] at scaled
  have slice : (∫ z in u t..v t, f (1+t*z))=(9*t^4)*(∫ z in u t..v t, B t z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    have low := hz.1
    change min (u t) (v t) ≤ z at low
    have denom : 1/2 ≤ 1+t*z := by
      rcases le_total (u t) (v t) with e | e
      · rw [min_eq_left e] at low
        linarith [mul_le_mul_of_nonneg_left low pos.le]
      · rw [min_eq_right e] at low
        linarith [mul_le_mul_of_nonneg_left low pos.le]
    dsimp [B,f]
    rw [layer_slope s z pos.ne',max_eq_right denom]
    ring
  change _ = (∫ z in (1+t*u t)..(1+t*v t), f z)/(9*t^5)
  rw [← scaled,slice]
  field_simp


end ClassicalLienard.Octic
