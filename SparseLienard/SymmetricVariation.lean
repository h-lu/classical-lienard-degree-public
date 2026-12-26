module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingArc

public section

/-! A first variation along all first-order-flat secondary parameters
controls symmetric differences uniformly in a bounded quadratic band. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

theorem flat_of_quadratic {s : ℝ → ℝ} {B : ℝ} (bound : ∀ t, |s t|≤B*t^2) :
    s 0=0 ∧ HasDerivAt s 0 0 := by
  have sz := abs_nonpos_iff.mp (show |s 0|≤0 by simpa using bound 0)
  refine ⟨sz,hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  simp only [zero_add,sz,sub_zero,smul_eq_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (.of_forall fun x => abs_nonneg (x⁻¹*s x)) (g := fun t : ℝ => B*|t|) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t≠0 := ht
    rw [abs_mul,abs_inv,inv_mul_eq_div,div_le_iff₀ (abs_pos.mpr ne)]
    exact (bound t).trans_eq (by rw [mul_assoc,← sq, sq_abs])
  · simpa only [id_eq,mul_zero,abs_zero] using ((continuous_id.abs.continuousAt (x := (0:ℝ))).tendsto.const_mul B).mono_left nhdsWithin_le_nhds

theorem central_difference_sign {f : ℝ → ℝ} {a v : ℝ} (d : HasDerivAt f v 0) (pos : 0<a*v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0<a*(f t-f (-t)) := by
  have dn : HasDerivAt (fun t => f (-t)) (-v) 0 := by
    have at0 : HasDerivAt f v (-(0:ℝ)) := by simpa using d
    simpa [Function.comp_def,Pi.neg_def] using at0.comp (0:ℝ) (hasDerivAt_id (0:ℝ)).neg
  have gap := (d.sub dn).tendsto_slope_zero_right
  have lim : Tendsto (fun t : ℝ => a*(t⁻¹*(f t-f (-t)))) (𝓝[>] 0) (𝓝 (a*(v- -v))) := by
    simpa [smul_eq_mul] using gap.const_mul a
  filter_upwards [lim.eventually_const_lt (show 0<a*(v- -v) by linarith only [pos]),self_mem_nhdsWithin] with t gp tp
  have p : 0<t := tp
  exact pos_of_mul_pos_right (a := t⁻¹) (by linarith only [gp]) (inv_nonneg.mpr p.le)

theorem uniform_flat_central_sign {F : ℝ × ℝ → ℝ} {a v : ℝ} (pos : 0<a*v)
    (variation : ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 →
      HasDerivAt (fun t => F (t,s t)) v 0) {B : ℝ} (bn : 0≤B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤B*t^2 → 0<a*(F (t,u)-F (-t,-u)) := by
  classical
  let bad := fun (t u : ℝ) => |u|≤B*t^2 ∧ ¬0<a*(F (t,u)-F (-t,-u))
  let pick := fun t => if h : ∃ u, bad t u then h.choose else (0:ℝ)
  have picked (t) : |pick t|≤B*t^2 := by
    dsimp only [pick]; split
    · rename_i h; exact h.choose_spec.1
    · rw [abs_zero]; positivity
  let s := fun t => if 0<t then pick t else -pick (-t)
  have sb (t : ℝ) : |s t|≤B*t^2 := by
    dsimp only [s]; split
    · exact picked t
    · simpa only [abs_neg,neg_sq] using picked (-t)
  obtain ⟨sz,sd⟩ := flat_of_quadratic sb
  filter_upwards [central_difference_sign (variation s sd sz) pos,self_mem_nhdsWithin] with t good tp
  have p : 0<t := tp
  have pair : 0<a*(F (t,pick t)-F (-t,-pick t)) := by simpa [s,p,not_lt.mpr (neg_nonpos.mpr p.le)] using good
  intro u bd
  by_contra fail
  have ex : ∃ u, bad t u := ⟨u,bd,fail⟩
  have neg := ex.choose_spec.2
  exact neg (by simpa [pick,ex] using pair)

end SparseLienard
