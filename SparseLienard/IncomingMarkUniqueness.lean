module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalScaleLimits

public section

/-! A physical trajectory entering from a prescribed height necessarily
has the canonical radial intercept. Along physical time the discrepancy
with the radial graph satisfies a homogeneous scalar contraction equation. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology

theorem PhysicalIncomingMark.on_graph {P : ℝ[X]} {σ h b : ℝ} {f : ℝ → ℝ}
    (mark : PhysicalIncomingMark P σ h b) (unit : σ*σ=1)
    (F : IncomingGraph (fun x => P.eval (σ*x)) 1 h f) : b=f 0 := by
  obtain ⟨T,tp,γ,ode,axisHit,dec,escape,level⟩ := mark
  let J := Ioc (-T) 0
  let r := fun t => σ*γ t 0
  let y := fun t => γ t 1
  let s := fun t => y t-f (r t)
  have endTime : (0:ℝ)∈J := ⟨neg_lt_zero.mpr tp,le_rfl⟩
  have r0 : r 0=0 := by simp [r,axisHit]
  have mapped : MapsTo r J (Ici 0) := fun t ht => r0 ▸ dec.antitoneOn ht endTime ht.2
  have rc : ContinuousOn r J := continuousOn_const.mul ((continuous_apply 0).comp_continuousOn ode.continuousOn)
  have yc : ContinuousOn y J := (continuous_apply 1).comp_continuousOn ode.continuousOn
  have sc : ContinuousOn s J := yc.sub (F.graph.continuous.comp rc mapped)
  let slope := fun t => r t/(P.eval (σ*r t)-f (r t))
  have nonneg (t : ℝ) (ht : t∈J) : 0 ≤ slope t := div_nonneg (mapped ht) (sub_pos.mpr (F.graph.below _ (mapped ht))).le
  have derivative (t : ℝ) (ht : t∈Ioo (-T) 0) : HasDerivAt s (-(slope t)*s t) t := by
    have tm : t∈J := ⟨ht.1,ht.2.le⟩
    have d := (ode t tm).hasDerivAt (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
    have xp : 0<r t := r0 ▸ dec tm endTime ht.2
    have sr : σ*r t=γ t 0 := by dsimp [r]; rw [← mul_assoc,unit,one_mul]
    have dr : HasDerivAt r (y t-P.eval (σ*r t)) t := by
      simpa only [r,y,sr,Pi.smul_apply,smul_eq_mul,field_x,← mul_assoc,unit,one_mul] using (hasDerivAt_pi.mp d 0).const_mul σ
    have dy : HasDerivAt y (-r t) t := by
      simpa only [y,r,Pi.smul_apply,smul_eq_mul,field_y,neg_one_mul,mul_neg] using hasDerivAt_pi.mp d 1
    have df : HasDerivAt f (slope t) (r t) := by
      simpa only [slope,one_mul] using F.graph.equation (r t) (by simpa only [interior_Ici,mem_Ioi] using xp)
    have product : slope t*(P.eval (σ*r t)-f (r t))=r t := div_mul_cancel₀ _ (sub_pos.mpr (F.graph.below _ xp.le)).ne'
    convert! dy.sub (df.comp t dr) using 1
    dsimp only [s]
    linarith only [product]
  have anti : AntitoneOn (fun t => (s t)^2) J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _) (sc.pow 2) (f' := fun t => -2*slope t*(s t)^2)
    · intro t ht
      rw [interior_Ioc] at ht
      convert! ((derivative t ht).pow 2).hasDerivWithinAt using 1
      ring
    · intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nonneg _ (interior_subset ht))) (sq_nonneg _)
  have origin : Tendsto (fun t => (s t)^2) (𝓝[>] (-T)) (𝓝 0) := by
    simpa only [s,y,r,Function.comp_apply,sub_self,zero_pow (by decide : 2≠0)] using (level.sub (F.atInfinity.comp escape)).pow 2
  have le : (s 0)^2≤0 := ge_of_tendsto origin (by
    filter_upwards [Ioc_mem_nhdsGT endTime.1] with t ht
    exact anti ht endTime ht.2)
  have z : s 0=0 := by nlinarith [sq_nonneg (s 0)]
  exact sub_eq_zero.mp (by simpa only [s,y,r0,axisHit,axis_y] using z : b-f 0=0)

theorem PhysicalIncomingMark.eq_incomingHit {P : ℝ[X]} {σ h b c d K : ℝ}
    (mark : PhysicalIncomingMark P σ h b) (unit : σ*σ=1) (dvd : X^2∣P) (cp : 0<c) (dp : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) : b=incomingHit P 1 σ h := by
  let W := polynomialIncomingFamily dvd zero_lt_one unit cp dp tail
  exact (mark.on_graph unit (W.solves h)).trans ((W.solves h).incomingHit_eq zero_le_one).symm

end SparseLienard
