module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FiniteClock
public import ClassicalLienard.InwardWeight
public import ClassicalLienard.PhysicalGaps
import all ClassicalLienard.CoreTiltLoss
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.CoreEnvelope

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private core_compact_lipschitz from ClassicalLienard.CoreTiltLoss
open private normalized_graph from ClassicalLienard.QuadraticCore

/-- Uniform control of the linear contribution on actual finite upper
flights. Only a lower bound for the turn and a bound for the loss of
ordinate are needed. -/
theorem finite_tilt_budget {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    {η σ d : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (dp : 0<d) (M : ℝ) :
    ∃ E : CoreParameter → ℝ, Tendsto E coreFilter (𝓝 0) ∧
      ∀ᶠ p in coreFilter, let ρ := η/p.1
        let Q := tilt P ((p.2:ℝ)*ρ)
        ∀ (h b : ℝ) (F : HalfFlight (field Q (ρ^2)) σ h b) (t : ℝ),
          t∈Ioo 0 F.time → F.path t 1=Q.eval (F.path t 0) → 2*d<σ*F.path t 0 →
          h-b≤M → ρ*(ρ^2*(F.time-t))≤E p := by
  obtain ⟨K,one,lip⟩ := core_compact_lipschitz P σ d
  obtain ⟨c,cp,axis⟩ := core_axis_floor_on zero slope
  let C := min c 1
  have cp' : 0<C := lt_min cp zero_lt_one
  have kp := zero_lt_one.trans_le one
  let D := C/(10*K)
  have Dp : 0<D := div_pos cp' (by positivity)
  let ρ := fun p : CoreParameter => η/p.1
  let A := M/d+2*d/C+4*K*(Real.log d-Real.log D)
  let E := fun p : CoreParameter => ρ p*A-(Real.log (ρ p)*ρ p)*(8*K)
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have pos := (sc.eventually (eventually_gt_atTop (0:ℝ))).mono (fun p hp => show 0<ρ p from div_pos ep hp)
  have log := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  have lim : Tendsto (fun p => Real.log (ρ p)*ρ p) coreFilter (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using log
  refine ⟨E,by simpa [E] using (small.mul_const A).sub (lim.mul_const (8*K)),?_⟩
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have su : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  filter_upwards [pos,small.eventually_le_const zero_lt_one,small.eventually_le_const dp] with p hp h1 hd
  dsimp only
  intro h b F t ht turn room ordinates
  let Q := tilt P ((p.2:ℝ)*ρ p)
  let q := fun x => Q.eval (σ*x)
  have q0 : Q.eval 0=0 := by simp [Q,zero]
  have sqsmall : (ρ p)^2≤ρ p := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hp.le]
  obtain ⟨y,G,_,duration⟩ := inward_clock_split F (sq_pos_of_pos hp) unit q0 ht turn dp room
  have floor := axis (ρ p) ⟨hp,h1⟩ p.2 p.2.2 σ side y (G.mono (Icc_subset_Icc_right (by linarith only [hd,dp])))
  have qc : Continuous q := Q.continuous.comp (continuous_const.mul continuous_id)
  have estimate := inverse_integral_on G qc (by simpa only [q,mul_zero] using q0) (sq_pos_of_pos hp)
    (sqsmall.trans h1) (sqsmall.trans hd) one cp' (min_le_right ..)
    ((mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg (ρ p))).trans floor)
    (lip (ρ p) ⟨hp.le,h1⟩ p.2 p.2.2 su)
  have cost := duration.trans (add_le_add (div_le_div_of_nonneg_right ordinates dp.le) estimate.2)
  apply (mul_le_mul_of_nonneg_left cost hp.le).trans_eq
  rw [show C*(ρ p)^2/(10*K)=D*(ρ p)^2 by dsimp [D]; ring,Real.log_div dp.ne' (mul_pos Dp (sq_pos_of_pos hp)).ne',
    Real.log_mul Dp.ne' (sq_pos_of_pos hp).ne',Real.log_pow]
  dsimp only [E,A]; ring

/-- Uniform approximation to the inward divergence throughout a compact
interval of turns. The terminal ordinate and the time are those of the
actual finite flight, including its turn and its final hit on the axis. -/
theorem compact_core_inward_cost {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ d R : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (dp : 0<d) (rp : 0≤R) (H : ℝ)
    (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    ∃ E : CoreParameter → ℝ, Tendsto E coreFilter (𝓝 0) ∧
      ∀ᶠ p in coreFilter, let ρ := η/p.1
        let Q := tilt P ((p.2:ℝ)*ρ)
        ∀ (h b : ℝ) (F : HalfFlight (field Q (ρ^2)) σ h b) (t : ℝ),
          h≤H → t∈Ioo 0 F.time → F.path t 1=Q.eval (F.path t 0) →
          2*d<σ*F.path t 0 → σ*F.path t 0≤R →
          |ρ^2*(∫ v in t..F.time, σ*Q.derivative.eval (F.path v 0))-
            inwardAction (fun x => P.eval (σ*x)) g (σ*F.path t 0)|≤E p := by
  let ρ := fun p : CoreParameter => η/p.1
  let q := fun x => P.eval (σ*x)
  let m := cappedTailMinimum q 0 0
  obtain ⟨A,sp⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn g.continuous.continuousOn
  let V := |A|+|g.eval 0|+∫ x in (0:ℝ)..R, |g.derivative.eval x|
  have vn : 0≤V := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (intervalIntegral.integral_nonneg rp (fun _ _ => abs_nonneg _))
  have var (x : ℝ) (hx : x∈Icc 0 R) : slopeVariation g x≤V := by
    have bound := (sp x hx).trans (le_abs_self A)
    rw [Real.norm_eq_abs] at bound
    have sub := intervalIntegral.integral_mono_interval (μ:=volume) (le_refl (0:ℝ)) hx.1 hx.2
      (Eventually.of_forall fun z => abs_nonneg (g.derivative.eval z)) (g.derivative.continuous.abs.intervalIntegrable 0 R)
    dsimp only [slopeVariation,V]; linarith only [bound,sub]
  obtain ⟨E,e0,time⟩ := finite_tilt_budget zero slope ep side dp (H-m+1)
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have G := (core_incoming_envelope zero slope deg even top ep side (Y:=0) (A:=0)).tendsto_at (by simp : (0:ℝ)∈Icc 0 0)
  refine ⟨fun p => E p+ρ p*(2*R*V),by simpa using e0.add (small.mul_const (2*R*V)),?_⟩
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have su : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  have mlo : m-1 < m := by linarith
  filter_upwards [time,sc.eventually (eventually_gt_atTop (0:ℝ)),G.eventually_const_lt mlo] with p tb lp bottom
  dsimp only
  intro h b F t hh tm turn low high
  let Q := tilt P ((p.2:ℝ)*ρ p)
  let radius := σ*F.path t 0
  have hp : 0<ρ p := div_pos ep lp
  have sqp := sq_pos_of_pos hp
  have q0 : Q.eval 0=0 := by simp [Q,zero]
  have rad : 0<radius := F.side t tm
  have s := var radius ⟨rad.le,high⟩
  have comp := tilted_inward_action P g hp.le p.2.2 side rad.le
  have st := inward_weight_error g F sqp unit q0 tm turn
  rw [Real.sqrt_sq hp.le] at st
  let regular := fun v => (σ*F.path v 0)*g.eval (σ*F.path v 0)
  have cb := (incoming_gap_identity q0 unit F (normalized_graph zero slope deg even top hp p.2.2 side 0)).1
  change 0<b-coreRadialIncoming P η σ 0 p 0 at cb
  change m-1<coreRadialIncoming P η σ 0 p 0 at bottom
  have loss := tb h b F t tm turn low (by linarith only [hh,cb,bottom])
  have rotated (v : ℝ) : σ*Q.derivative.eval (F.path v 0)=regular v+σ*((p.2:ℝ)*ρ p) := by
    have base := weight (σ*F.path v 0)
    rw [← mul_assoc,unit,one_mul] at base
    simp only [Q,tilt,derivative_add,derivative_C_mul_X,eval_add,eval_C,mul_add]
    exact congrArg (·+_) base.symm
  have rc : ContinuousOn regular (Icc t F.time) := by
    have xc := continuousOn_const (c:=σ) |>.mul ((continuous_apply 0).comp_continuousOn
      (F.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le)))
    exact xc.mul (g.continuous.comp_continuousOn xc)
  have realInt := intervalIntegral.integral_add (μ:=volume) (rc.intervalIntegrable_of_Icc tm.2.le)
    ((continuous_const (y:=σ*((p.2:ℝ)*ρ p))).intervalIntegrable t F.time)
  have ad : |σ*(p.2:ℝ)|≤1 := by rw [abs_mul,su,one_mul]; exact abs_le.mpr ⟨p.2.2.1,p.2.2.2.trans zero_le_one⟩
  have clock : |(ρ p)^2*((F.time-t)*(σ*((p.2:ℝ)*ρ p)))|≤E p := by
    rw [show (ρ p)^2*((F.time-t)*(σ*((p.2:ℝ)*ρ p)))=(σ*(p.2:ℝ))*(ρ p*((ρ p)^2*(F.time-t))) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg hp.le (mul_nonneg sqp.le (sub_nonneg.mpr tm.2.le)))]
    exact (mul_le_mul_of_nonneg_right ad (mul_nonneg hp.le (mul_nonneg sqp.le (sub_nonneg.mpr tm.2.le)))).trans
      ((one_mul _).le.trans loss)
  let action := inwardAction (fun x => Q.eval (σ*x)) g radius
  let target := inwardAction q g radius
  have v1 : |g.eval 0|+(∫ x in (0:ℝ)..radius, |g.derivative.eval x|)≤V := by
    dsimp only [slopeVariation] at s
    linarith only [s,abs_nonneg (g.eval radius)]
  have up : ρ p*radius≤ρ p*R := mul_le_mul_of_nonneg_left high hp.le
  have bound (u : ℝ) (un : 0≤u) (leV : u≤V) : ρ p*radius*u≤ρ p*R*V :=
    mul_le_mul up leV un (mul_nonneg hp.le rp)
  have h1 : |(ρ p)^2*(∫ v in t..F.time, regular v)-action|≤ρ p*R*V :=
    st.trans (bound _ (add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg rad.le (fun _ _ => abs_nonneg _))) v1)
  have h2 : |action-target|≤ρ p*R*V := comp.trans (bound _ (slopeVariation_nonneg g rad.le) s)
  change |(ρ p)^2*(∫ v in t..F.time, σ*Q.derivative.eval (F.path v 0))-target|≤_
  simp_rw [rotated]
  rw [realInt,intervalIntegral.integral_const,smul_eq_mul,mul_add]
  apply (abs_le.mpr ⟨?_,?_⟩) <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp clock).1,(abs_le.mp clock).2]

end ClassicalLienard

