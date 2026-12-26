module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.PhysicalGaps
public import SparseLienard.ProfileComparison
public import SparseLienard.TailCoefficient
import all Mathlib.Basic.Real.Basic

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field incomingHit
set_option maxHeartbeats 600000

theorem incomingHit_continuous {P : ℝ[X]} (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) {σ : ℝ} (side : σ=1 ∨ σ= -1) :
    Continuous (incomingHit P 1 σ) := by
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨_,tail⟩ := even_polynomial_tail rfl even top side
  obtain ⟨F⟩ := incoming_family_of_focus zero (by simpa using focus) zero_lt_one unit (half_pos top)
    (by exact_mod_cast deg : (2:ℝ)<P.natDegree) tail
  exact (F.lipschitz zero_le_one (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn).continuous.congr
    (fun h => ((F.solves h).incomingHit_eq zero_le_one).symm)

theorem incomingHit_tilt {P : ℝ[X]} (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) {σ : ℝ} (side : σ=1 ∨ σ= -1) (y : ℝ) :
    Tendsto (fun a => incomingHit (tilt P a) 1 σ y) (𝓝 0) (𝓝 (incomingHit P 1 σ y)) := by
  classical
  let K := {a : ℝ | |a|<1 ∧ |P.derivative.eval 0+a|<2}
  have cover : K∈𝓝 0 := by
    have g : Continuous (fun a : ℝ => |P.derivative.eval 0+a|) := (continuous_const.add continuous_id).abs
    exact (continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num : |(0:ℝ)|<1)).and
      (g.continuousAt.eventually_lt continuousAt_const (by simpa using focus : |P.derivative.eval 0+0|<2))
  let u := fun a : ℝ => if a∈K then a else 0
  have inside (a : ℝ) : u a∈K := by
    by_cases mem : a∈K
    · simpa only [u,ite_eq_left mem] using mem
    · rw [show u a=0 by simp [u,mem]]; exact ⟨by norm_num,by simpa using focus⟩
  have conv : Tendsto u (𝓝 0) (𝓝 0) := tendsto_id.congr' ((show ∀ᶠ a in 𝓝 0, a∈K from cover).mono fun a ha => by simp [u,ha])
  let c := P.leadingCoeff/2
  have cp : 0<c := half_pos top
  have dr : (2:ℝ)<P.natDegree := by exact_mod_cast deg
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨_,tail⟩ := even_polynomial_tail rfl even top side
  obtain ⟨R,grow⟩ := power_tail_add_monomial (m:=1) unit cp (by norm_num; linarith : (1:ℝ)<P.natDegree) tail 1
  let Q := fun a => tilt P (u a)
  have tails (a : ℝ) (x : ℝ) (hx : R≤x) : c/2*x^(P.natDegree:ℝ)≤(Q a).eval (σ*x) := by
    simpa only [Q,tilt,pow_one] using grow x hx (u a) (inside a).1.le
  have t0 (x : ℝ) (hx : R≤x) : c/2*x^(P.natDegree:ℝ)≤P.eval (σ*x) := by
    simpa using grow x hx 0 (by norm_num)
  obtain ⟨F⟩ := incoming_family_of_focus zero (by simpa using focus) zero_lt_one unit (half_pos cp) dr t0
  have has (a : ℝ) := incoming_family_of_focus (P:=Q a) (by simpa [Q] using zero)
    (by simpa [Q,tilt] using (inside a).2 : |(Q a).derivative.eval 0|<2*Real.sqrt 1) zero_lt_one unit (half_pos cp) dr (tails a)
  let N := fun a => (has a).some
  have localConv (B : ℝ) (_ : 0≤B) :
      TendstoUniformlyOn (fun a x => (Q a).eval (σ*x)) (fun x => P.eval (σ*x)) (𝓝 0) (Icc 0 B) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hp
    filter_upwards [(conv.abs.mul_const B).eventually_lt_const (by simpa using hp : |(0:ℝ)| * B<η)] with a bound x hx
    have s : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
    simpa [Real.dist_eq,Q,tilt,abs_mul,s,abs_of_nonneg hx.1] using
      (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (u a))).trans_lt bound
  have rate := (incoming_intercepts_tendstoUniformlyOn (H:=y) F N zero_le_one (half_pos cp) dr t0 (.of_forall tails) localConv).tendsto_at (x:=y) (self_mem_Iic)
  rw [show F.intercept y=incomingHit P 1 σ y from ((F.solves y).incomingHit_eq zero_le_one).symm] at rate
  apply rate.congr'
  filter_upwards [cover] with a ha
  have eq := ((N a).solves y).incomingHit_eq zero_le_one
  change (N a).curve y 0=_
  simpa only [Q,u,ite_eq_left ha] using eq.symm

end ClassicalLienard

