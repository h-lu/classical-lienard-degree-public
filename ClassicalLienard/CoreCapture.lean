module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.PhysicalGaps
public import SparseLienard.CrestDescentGap
public import SparseLienard.R48FoldSplitMarks
import all ClassicalLienard.QuadraticCore

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology
open private core_normalization from ClassicalLienard.QuadraticCore

private theorem core_tilt_bound (P : ℝ[X]) {ρ a σ : ℝ} (rp : 0≤ρ) (rot : a∈Icc (-1:ℝ) 0)
    (side : σ=1 ∨ σ= -1) {r : ℝ} (rr : 0≤r) :
    |(tilt P (a*ρ)).eval (σ*r) - P.eval (σ*r)| ≤ ρ*r := by
  have ab : |a|≤1 := abs_le.mpr ⟨rot.1,rot.2.trans zero_le_one⟩
  have su : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  simp only [tilt,eval_add,eval_mul,eval_C,eval_X,add_sub_cancel_left,abs_mul,su,one_mul,
    abs_of_nonneg rr,abs_of_nonneg rp]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ab rp).trans_eq (one_mul ρ)) rr

private theorem normalized_flight {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {ρ a σ Y : ℝ} (rp : 0<ρ) (rot : a∈Icc (-1:ℝ) 0) (side : σ=1 ∨ σ= -1) (yp : 0<Y) :
    ∃ b, Nonempty (HalfFlight (field (tilt P (a*ρ)) (ρ^2)) σ Y b) := by
  let Q := tilt P (a*ρ)
  have degree : Q.natDegree=P.natDegree := tilt_degree (by omega) _
  have lead : 0<Q.leadingCoeff := by
    change 0<(tilt P (a*ρ)).coeff Q.natDegree; rwa [degree,tilt_coeff (by omega),coeff_natDegree]
  have focus : |Q.derivative.eval 0|<2*Real.sqrt (ρ^2) := by
    simp only [Q,tilt,derivative_add,derivative_C_mul_X,eval_add,slope,zero_add,eval_C,Real.sqrt_sq rp.le,abs_mul,abs_of_pos rp]
    exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith only [rot.1],by linarith only [rot.2]⟩) rp
  obtain ⟨K,h⟩ := even_polynomial_tail (P:=Q) degree even lead side
  exact halfFlight_of_coercive_focus (P:=Q) (by simpa [Q] using zero) (sq_pos_of_pos rp) focus
    (by rcases side with rfl|rfl <;> norm_num) yp
    (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,h⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos lead)))

/-- Actual radial turn of the physical upper launch, in units of L. -/
def coreTurn (P : ℝ[X]) (η σ Y : ℝ) (p : CoreParameter) : ℝ :=
  turnRadius (quadraticCore P η p.1 p.2) 1 σ (verticalScale η p.1*Y)/p.1

private theorem core_turn_scaled {P : ℝ[X]} {η L a σ Y b : ℝ} (zero : P.eval 0=0)
    (ep : 0<η) (lp : 0<L) (F : HalfFlight (field (tilt P (a*(η/L))) ((η/L)^2)) σ Y b) :
    turnRadius (quadraticCore P η L a) 1 σ (verticalScale η L*Y)/L =
      turnRadius (tilt P (a*(η/L))) ((η/L)^2) σ Y := by
  let S := verticalScale η L
  have sp : 0<S := div_pos (sq_pos_of_pos lp) ep
  have unit : (η/L)^2*(S/L)^2=1 := by dsimp [S,verticalScale]; field_simp
  have eq := F.turnRadius_rescale (sq_pos_of_pos (div_pos ep lp)) (by simpa using zero) lp sp
  rw [unit,core_normalization P ep lp a] at eq
  exact (div_eq_iff lp.ne').mpr (eq.trans (mul_comm ..))

private theorem turn_bracket {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y r R : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y)
    (rr : 0≤r) (rp : 0<R) (early : ∀ x∈Icc 0 r, P.eval (σ*x)<Y) (barrier : Y<P.eval (σ*R)) :
    ∀ᶠ p in coreFilter, r<coreTurn P η σ Y p ∧ coreTurn P η σ Y p≤R := by
  let q := fun x => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨x,hx,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rr) qc.continuousOn
  let δ := (Y-q x)/3
  have dp : 0<δ := div_pos (sub_pos.mpr (early _ hx)) (by norm_num)
  have low : q x+2*δ<Y := by dsimp [δ]; linarith only [early _ hx]
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto (fun p : CoreParameter => η/p.1) coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have s (z : ℝ) : Tendsto (fun p : CoreParameter => (η/p.1)*z) coreFilter (𝓝 0) := by simpa using small.mul_const z
  filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ)),(s r).eventually_lt_const dp,
    (s R).eventually_lt_const (sub_pos.mpr barrier)] with p lp smallR far
  let ρ := η/p.1
  let Q := tilt P ((p.2:ℝ)*ρ)
  have hp : 0<ρ := div_pos ep lp
  obtain ⟨b,⟨F⟩⟩ := normalized_flight zero slope deg even top hp p.2.2 side yp
  have bounds := F.turn_radius_bounds (sq_pos_of_pos hp) (by rcases side with rfl|rfl <;> norm_num)
    (by simpa [ρ] using zero) rp (M:=q x+δ) (by
      have diff := (abs_le.mp (core_tilt_bound P hp.le p.2.2 side rp.le)).1
      linarith only [far,diff]) (by
        intro u hu
        have diff := (abs_le.mp (core_tilt_bound P hp.le p.2.2 side hu.1)).2
        have cmp : P.eval (σ*u)≤q x := maximal hu
        linarith only [diff,cmp,mul_le_mul_of_nonneg_left hu.2 hp.le,smallR])
    (by rw [Real.sqrt_sq hp.le]; linarith only [low,smallR])
  rwa [coreTurn,core_turn_scaled zero ep lp F]

/-- A regular first rising root captures the turn of the physical upper
launch. The convergence is uniform over the whole interval of linear tilts.
The limiting radius is the first root even inside an open fold window. -/
theorem core_turn_capture {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y v : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y)
    (vp : 0<v) (root : P.eval (σ*v)=Y) (before : ∀ x∈Ico 0 v, P.eval (σ*x)<Y)
    (rise : 0<σ*P.derivative.eval (σ*v)) :
    Tendsto (coreTurn P η σ Y) coreFilter (𝓝 v) := by
  let q := fun x => P.eval (σ*x)
  have der : HasDerivAt q (σ*P.derivative.eval (σ*v)) v := by
    convert! (P.hasDerivAt (σ*v)).comp v ((hasDerivAt_id v).const_mul σ) using 1; ring
  have after (b : ℝ) (vb : v<b) : ∃ R∈Ioo v b, Y<q R := by
    have inc := der.tendsto_slope_zero_right.eventually_const_lt rise
    obtain ⟨t,up,small,pos⟩ := (inc.and (((eventually_lt_nhds (sub_pos.mpr vb)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    have h : 0<t := pos
    have grows : q v<q (v+t) := sub_pos.mp (pos_of_mul_pos_right (by simpa only [smul_eq_mul] using up) (inv_nonneg.mpr h.le))
    exact ⟨v+t,⟨by linarith only [h],by linarith only [small]⟩,root ▸ grows⟩
  apply tendsto_order.mpr
  constructor
  · intro a av
    obtain ⟨r,hr,rv⟩ := exists_between (max_lt vp av)
    obtain ⟨R,hR,big⟩ := after (v+1) (by linarith)
    have bounds := turn_bracket zero slope deg even top ep side yp ((le_max_left ..).trans hr.le) (vp.trans hR.1)
      (fun z hz => before z ⟨hz.1,hz.2.trans_lt rv⟩) big
    exact bounds.mono fun p h => ((le_max_right ..).trans_lt hr).trans h.1
  · intro b vb
    obtain ⟨R,hR,big⟩ := after b vb
    have bounds := turn_bracket zero slope deg even top ep side yp (r:=0) le_rfl (vp.trans hR.1)
      (fun z hz => before z ⟨hz.1,hz.2.trans_lt vp⟩) big
    exact bounds.mono fun p h => h.2.trans_lt hR.2

end ClassicalLienard

