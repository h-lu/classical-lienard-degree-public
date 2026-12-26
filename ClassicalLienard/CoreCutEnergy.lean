module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreTiltLoss
public import SparseLienard.CappedCut
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.CoreCapture
import all SparseLienard.CappedCut
import all ClassicalLienard.CoreEnvelope

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private normalized_graph from ClassicalLienard.QuadraticCore
open private core_tilt_bound from ClassicalLienard.CoreCapture
open private cap_continuous from SparseLienard.CappedCut

private theorem frequency_log {ι : Type*} {l : Filter ι} {ρ f : ι → ℝ} {c B : ℝ}
    (small : Tendsto ρ l (𝓝 0)) (pos : ∀ᶠ i in l, 0<ρ i) (cp : 0<c)
    (floor : ∀ᶠ i in l, c*(ρ i)^2≤f i) (cap : ∀ᶠ i in l, f i≤B) :
    Tendsto (fun i => (ρ i)^2*Real.log (f i)) l (𝓝 0) := by
  have log := (tendsto_log_mul_rpow_nhdsGT_zero (r:=2) (by norm_num)).comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  have log0 : Tendsto (fun i => Real.log (ρ i)*(ρ i)^2) l (𝓝 0) := by
    simpa only [Real.rpow_two,Function.comp_def] using log
  have low : Tendsto (fun i => (ρ i)^2*Real.log c+2*(Real.log (ρ i)*(ρ i)^2)) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] using ((small.pow 2).mul_const (Real.log c)).add (log0.const_mul 2)
  have high : Tendsto (fun i => (ρ i)^2*Real.log B) l (𝓝 0) := by simpa using (small.pow 2).mul_const (Real.log B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [floor,pos] with i h hp
    have l := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos cp (sq_pos_of_pos hp)) h) (sq_nonneg (ρ i))
    rw [Real.log_mul cp.ne' (sq_pos_of_pos hp).ne',Real.log_pow] at l
    push_cast at l
    linarith only [l]
  · filter_upwards [floor,pos,cap] with i h hp b
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ((mul_pos cp (sq_pos_of_pos hp)).trans_le h) b) (sq_nonneg (ρ i))

/-- Energy of the actual prescribed-height curve up to a fixed radial
section strictly beyond the last entrance root. -/
def coreCutEnergy (P : ℝ[X]) (η σ Y R : ℝ) (p : CoreParameter) :=
  let ρ := η/p.1
  let q := fun x => (tilt P ((p.2:ℝ)*ρ)).eval (σ*x)
  let y := coreRadialIncoming P η σ Y p
  ∫ x in (0:ℝ)..R, (ρ^2)^2*x/(q x-y x)^2

/-- Arbitrary folds are permitted. The regular part of the normalized
divergence is the action of the height-capped running minimum. The
frequency-dependent linear part, and both logarithmic endpoint terms,
vanish uniformly in the rotating coefficient. -/
theorem core_cut_energy_limit {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y R : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (rp : 0<R)
    (past : ∀ x≥R, Y≤P.eval (σ*x)) (away : Y<P.eval (σ*R))
    (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    Tendsto (coreCutEnergy P η σ Y R) coreFilter
      (𝓝 (cappedInwardAction (fun x => P.eval (σ*x)) g Y R)) := by
  let ρ := fun p : CoreParameter => η/p.1
  let q := fun x => P.eval (σ*x)
  let Q := fun (p : CoreParameter) x => (tilt P ((p.2:ℝ)*ρ p)).eval (σ*x)
  let y := coreRadialIncoming P η σ Y
  let m := fun x => min Y (suffixMin q R x)
  let W := slopeVariation g R
  have wn : 0≤W := slopeVariation_nonneg g rp.le
  have smooth : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using (Polynomial.contDiff_aeval (𝕜:=ℝ) P 1)).comp
    (contDiff_const.mul contDiff_id)
  have mc : ContinuousOn m (Icc 0 R) := cap_continuous smooth R Y
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have pos := (sc.eventually (eventually_gt_atTop (0:ℝ))).mono (fun p h => show 0<ρ p from div_pos ep h)
  have norm (p : CoreParameter) (hp : 0<ρ p) : IncomingGraph (Q p) ((ρ p)^2) Y (y p) :=
    normalized_graph zero slope deg even top hp p.2.2 side Y
  have Qc (p : CoreParameter) : Continuous (Q p) := (tilt P ((p.2:ℝ)*ρ p)).continuous.comp (continuous_const.mul continuous_id)
  have uniform := core_incoming_envelope zero slope deg even top ep side Y R
  have cap (x : ℝ) (hx : x∈Icc 0 R) : cappedTailMinimum q Y x=m x :=
    cappedTailMinimum_eq_finite hx.2 smooth.continuous.continuousOn past
  have atZ (x : ℝ) (hx : x∈Icc 0 R) : Tendsto (fun p => y p x) coreFilter (𝓝 (m x)) := cap x hx ▸ uniform.tendsto_at hx
  obtain ⟨C,cp,axis⟩ := core_incoming_axis_floor zero slope
  have baseline := (atZ 0 (left_mem_Icc.mpr rp.le)).neg
  have bound : -m 0 < |m 0|+1 := by linarith only [neg_le_abs (m 0)]
  have flog : Tendsto (fun p : CoreParameter => (ρ p)^2*Real.log (-y p 0)) coreFilter (𝓝 0) := by
    apply frequency_log small pos cp _ (baseline.eventually_le_const bound)
    filter_upwards [pos,small.eventually_le_const zero_lt_one] with p hp h1
    exact axis (ρ p) ⟨hp,h1⟩ p.2 p.2.2 σ side Y _ (norm p hp)
  have ratio : Tendsto (fun p => ρ p*R) coreFilter (𝓝 0) := by simpa using small.mul_const R
  have boundary : Tendsto (fun p => Q p R) coreFilter (𝓝 (q R)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x:=q R)).sub ratio)
      (by simpa using (tendsto_const_nhds (x:=q R)).add ratio)
    all_goals filter_upwards [pos] with p hp
              have h := abs_le.mp (core_tilt_bound P hp.le p.2.2 side rp.le)
              change -(ρ p*R)≤Q p R-q R ∧ Q p R-q R≤ρ p*R at h
              linarith only [h.1,h.2]
  have gap : 0<q R-m R := sub_pos.mpr ((min_le_left ..).trans_lt away)
  have rlog : Tendsto (fun p : CoreParameter => (ρ p)^2*Real.log (Q p R-y p R)) coreFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),zero_mul] using (small.pow 2).mul
      ((boundary.sub (atZ R (right_mem_Icc.mpr rp.le))).log gap.ne')
  let reg := fun p : CoreParameter => ∫ x in (0:ℝ)..R, g.eval x*((ρ p)^2*x/(Q p x-y p x))
  have action : Tendsto reg coreFilter (𝓝 (cappedInwardAction q g Y R)) := by
    rw [Metric.tendsto_nhds]
    intro δ dp
    let e := δ/(W+1)
    have epos : 0<e := div_pos dp (by linarith)
    filter_upwards [pos,(Metric.tendstoUniformlyOn_iff.mp uniform) e epos] with p hp approx
    have G := (norm p hp).graph.mono (Icc_subset_Ici_self : Icc 0 R⊆Ici 0)
    have h := G.action_of_envelope g rp.le (Qc p).continuousOn mc (E:=e) (fun x hx => by
      have close := approx x hx
      rw [Real.dist_eq] at close
      simpa only [← cap x hx] using close.le)
    rw [Real.dist_eq]
    apply h.trans_lt
    change e*W<δ
    have div : e*(W+1)=δ := div_mul_cancel₀ _ (by linarith)
    linarith only [div,epos]
  let loss := fun p : CoreParameter => ρ p*(∫ x in (0:ℝ)..R,(ρ p)^2/(Q p x-y p x))
  have far := core_incoming_tilt_loss zero slope deg even top ep side (le_max_left 1 R) (fun _ => Y)
  have loss0 : Tendsto loss coreFilter (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds far
    all_goals filter_upwards [pos] with p hp
              have G := norm p hp
              let U := max 1 R
              let f := fun x => (ρ p)^2/(Q p x-y p x)
              have fc : ContinuousOn f (Icc 0 U) := continuousOn_const.div
                ((Qc p).continuousOn.sub (G.graph.continuous.mono Icc_subset_Ici_self)) (fun x hx => (sub_pos.mpr (G.graph.below x hx.1)).ne')
              have posF (x : ℝ) (hx : 0≤x) : 0≤f x := div_nonneg (sq_nonneg _) (sub_pos.mpr (G.graph.below x hx)).le
    · exact mul_nonneg hp.le (intervalIntegral.integral_nonneg rp.le (fun x hx => posF x hx.1))
    · apply mul_le_mul_of_nonneg_left _ hp.le
      have a := (fc.mono (Icc_subset_Icc_right (le_max_right 1 R))).intervalIntegrable_of_Icc (μ:=volume) rp.le
      have b := (fc.mono (Icc_subset_Icc_left rp.le)).intervalIntegrable_of_Icc (μ:=volume) (le_max_right 1 R)
      have sum := intervalIntegral.integral_add_adjacent_intervals a b
      have nonneg := intervalIntegral.integral_nonneg (μ:=volume) (le_max_right 1 R) (fun x hx => posF x (rp.le.trans hx.1))
      change (∫ x in (0:ℝ)..R, f x)≤∫ x in (0:ℝ)..U, f x
      linarith only [sum,nonneg]
  have rotated : Tendsto (fun p : CoreParameter => (σ*(p.2:ℝ))*loss p) coreFilter (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun p => -|loss p|) (h:=fun p => |loss p|)
      (by simpa using loss0.abs.neg) (by simpa using loss0.abs)
    all_goals filter_upwards with p
              have unit : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
              have a : |σ*(p.2:ℝ)|≤1 := by rw [abs_mul,unit,one_mul]; exact abs_le.mpr ⟨p.2.2.1,p.2.2.2.trans zero_le_one⟩
              have cmp := abs_le.mp ((abs_mul (σ*(p.2:ℝ)) (loss p)) ▸ (by simpa only [one_mul] using mul_le_mul_of_nonneg_right a (abs_nonneg (loss p))) : |(σ*(p.2:ℝ))*loss p|≤|loss p|)
    · exact cmp.1
    · exact cmp.2
  have total := ((action.add rotated).sub rlog).add flog
  apply (show Tendsto _ coreFilter (𝓝 (cappedInwardAction q g Y R)) by simpa only [add_zero,sub_zero] using total).congr'
  filter_upwards [pos] with p hp
  have G := (norm p hp).graph.mono (Icc_subset_Ici_self : Icc 0 R⊆Ici 0)
  let k := σ*(p.2:ℝ)*ρ p
  let dq := fun x => x*g.eval x+k
  have deriv (x : ℝ) : HasDerivAt (Q p) (dq x) x := by
    have h := ((tilt P ((p.2:ℝ)*ρ p)).hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ)
    convert! h using 1
    rw [show dq x=x*g.eval x+k from rfl,weight]
    simp [tilt,derivative_add,derivative_mul,k]; ring
  have eq := G.energy_on_cut (q':=dq) rp.le (Qc p).continuousOn ((continuous_id.mul g.continuous).add continuous_const).continuousOn (fun x _ => deriv x)
  have ic : ContinuousOn (fun x => (ρ p)^2/(Q p x-y p x)) (Icc 0 R) :=
    continuousOn_const.div ((Qc p).continuousOn.sub G.continuous) (fun x hx => (sub_pos.mpr (G.below x hx)).ne')
  have cg := ((g.continuous.continuousOn.mul ic).mul continuousOn_id).intervalIntegrable_of_Icc (μ:=volume) rp.le
  change IntervalIntegrable (fun x => g.eval x*((ρ p)^2/(Q p x-y p x))*x) volume 0 R at cg
  have ck := ic.intervalIntegrable_of_Icc (μ:=volume) rp.le
  have split : (∫ x in (0:ℝ)..R,(ρ p)^2*dq x/(Q p x-y p x)) =
      reg p+(σ*(p.2:ℝ))*loss p := by
    have point (x : ℝ) : (ρ p)^2*dq x/(Q p x-y p x)=g.eval x*((ρ p)^2/(Q p x-y p x))*x+k*((ρ p)^2/(Q p x-y p x)) := by dsimp [dq]; ring
    have kint : IntervalIntegrable (fun x => k*((ρ p)^2/(Q p x-y p x))) volume 0 R := ck.const_mul k
    simp only [point,intervalIntegral.integral_add cg kint,intervalIntegral.integral_const_mul]
    dsimp only [reg,loss,k]
    rw [mul_assoc (σ*(p.2:ℝ))]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _; ring
  have z0 : Q p 0=0 := by simp [Q,zero]
  change reg p+(σ*(p.2:ℝ))*loss p-(ρ p)^2*Real.log (Q p R-y p R)+(ρ p)^2*Real.log (-y p 0)=coreCutEnergy P η σ Y R p
  change _=(∫ x in (0:ℝ)..R,((ρ p)^2)^2*x/(Q p x-y p x)^2)
  rw [eq,split,z0,zero_sub]
  ring

end ClassicalLienard

