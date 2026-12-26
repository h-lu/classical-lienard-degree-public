module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.IncomingGapBounds
import all ClassicalLienard.CoreCapture
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.CoreEnvelope

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private core_tilt_bound normalized_flight core_turn_scaled turn_bracket from ClassicalLienard.CoreCapture
open private selectedCurve normalized_graph core_normalization from ClassicalLienard.QuadraticCore

/-- The physical, unsigned endpoint gap between an actual finite upper
reference and a ray with prescribed normalized terminal height. -/
def physicalIncomingGap (P : ℝ[X]) (η σ T Y : ℝ) (p : CoreParameter) :=
  coreIncoming P η p.1 p.2 σ Y +
    lowerHit (field (quadraticCore P η p.1 p.2) 1) σ (verticalScale η p.1*T)

private theorem scale_log {η : ℝ} (ep : 0<η) :
    Tendsto (fun p : CoreParameter => strength η p.1*Real.log (verticalScale η p.1)) coreFilter (𝓝 0) := by
  let ρ := fun p : CoreParameter => η/p.1
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have pos := (sc.eventually (eventually_gt_atTop (0:ℝ))).mono (fun p h => show 0<ρ p from div_pos ep h)
  have log := (tendsto_log_mul_rpow_nhdsGT_zero (r:=2) (by norm_num)).comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  have u : Tendsto (fun p => Real.log (ρ p)*(ρ p)^2) coreFilter (𝓝 0) := by simpa only [Real.rpow_two,Function.comp_def] using log
  apply (show Tendsto _ coreFilter (𝓝 (0:ℝ)) by simpa using ((small.pow 2).mul_const (Real.log η)).sub (u.const_mul 2)).congr'
  filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ))] with p lp
  have hp := div_pos ep lp
  have eq : verticalScale η p.1=η/((ρ p)^2) := by dsimp [verticalScale,ρ]; field_simp
  rw [eq,Real.log_div ep.ne' (sq_pos_of_pos hp).ne',Real.log_pow]
  change _=(ρ p)^2*_
  push_cast; ring

private theorem scaled_hit {P : ℝ[X]} {η L a σ T b : ℝ} (ep : 0<η) (lp : 0<L)
    (F : HalfFlight (field (tilt P (a*(η/L))) ((η/L)^2)) σ T b) :
    lowerHit (field (quadraticCore P η L a) 1) σ (verticalScale η L*T)=verticalScale η L*b := by
  let S := verticalScale η L
  have sp : 0<S := div_pos (sq_pos_of_pos lp) ep
  have E : (η/L)^2*(S/L)^2=1 := by dsimp [S,verticalScale]; field_simp
  have G := F.rescale lp sp
  rw [E,core_normalization P ep lp a] at G
  exact lowerHit_eq G

/-- The incoming half of the logarithmic comparison at a common finite
reference. A radial cut separates the last entrance root from the
reference turn. Both terms in the gap are ordinates of the true physical
polynomial, and the limit is uniform on the closed interval of tilts. -/
theorem core_incoming_gap_rate_at_cut {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ T Y R δ : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (tp : 0<T) (rp : 0<R) (dp : 0<δ)
    (before : ∀ x∈Icc 0 R, P.eval (σ*x)<T) (beyond : ∀ x≥R, Y+δ≤P.eval (σ*x))
    (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (cappedInwardAction (fun x => P.eval (σ*x)) g Y R)) := by
  let ρ := fun p : CoreParameter => η/p.1
  let ε := fun p : CoreParameter => (ρ p)^2
  let F := fun p : CoreParameter => tilt P ((p.2:ℝ)*ρ p)
  let Q := fun (p : CoreParameter) x => (F p).eval (σ*x)
  let y := fun (h : ℝ) => coreRadialIncoming P η σ h
  let b := fun p : CoreParameter => lowerHit (field (F p) (ε p)) σ T
  let q := fun x => P.eval (σ*x)
  let J := fun h => cappedInwardAction q g h R
  let result := fun p => -ε p*Real.log (b p-y Y p 0)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have smooth : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using (Polynomial.contDiff_aeval (𝕜:=ℝ) P 1)).comp
    (contDiff_const.mul contDiff_id)
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have posL := sc.eventually (eventually_gt_atTop (0:ℝ))
  have ne : Tendsto ε coreFilter (𝓝 0) := by simpa [ε] using small.pow 2
  have fg (p : CoreParameter) (hp : 0<ρ p) : Nonempty (HalfFlight (field (F p) (ε p)) σ T (b p)) := by
    obtain ⟨_,⟨H⟩⟩ := normalized_flight zero slope deg even top hp p.2.2 side tp
    change Nonempty (HalfFlight (field (F p) (ε p)) σ T (lowerHit (field (F p) (ε p)) σ T))
    rw [lowerHit_eq H]
    exact ⟨H⟩
  have ig (p : CoreParameter) (hp : 0<ρ p) (h : ℝ) : IncomingGraph (Q p) (ε p) h (y h p) :=
    normalized_graph zero slope deg even top hp p.2.2 side h
  have grow : Tendsto q atTop atTop := by
    obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl even top side
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  obtain ⟨B,bp,far⟩ := ((eventually_gt_atTop (0:ℝ)).and (grow.eventually_gt_atTop T)).exists
  have cut := (turn_bracket zero slope deg even top ep side tp rp.le bp before far).mono (fun _ h => h.1)
  have past (x : ℝ) (hx : R≤x) : Y≤q x := (le_add_of_nonneg_right dp.le).trans (beyond x hx)
  have strict : Y<q R := (lt_add_of_pos_right _ dp).trans_le (beyond R le_rfl)
  have E := core_cut_energy_limit zero slope deg even top ep side rp past strict weight
  have qconv : Tendsto (fun p => Q p R) coreFilter (𝓝 (q R)) := by
    have ratio : Tendsto (fun p => ρ p*R) coreFilter (𝓝 0) := by simpa using small.mul_const R
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x:=q R)).sub ratio)
      (by simpa using (tendsto_const_nhds (x:=q R)).add ratio)
    all_goals filter_upwards [posL] with p lp
              have h := abs_le.mp (core_tilt_bound P (div_pos ep lp).le p.2.2 side rp.le)
              change -(ρ p*R)≤Q p R-q R ∧ Q p R-q R≤ρ p*R at h
              linarith only [h.1,h.2]
  have yr := (core_incoming_envelope zero slope deg even top ep side Y R).tendsto_at (right_mem_Icc.mpr rp.le)
  have gr : 0<q R-cappedTailMinimum q Y R := sub_pos.mpr ((min_le_left ..).trans_lt strict)
  have logR : Tendsto (fun p => ε p*Real.log (Q p R-y Y p R)) coreFilter (𝓝 0) := by
    simpa only [zero_mul] using ne.mul ((qconv.sub yr).log gr.ne')
  have absRate : Tendsto result coreFilter (𝓝 (J Y)) := by
    apply tendsto_order.mpr
    constructor
    · intro low lt
      have lim : Tendsto (fun p => coreCutEnergy P η σ Y R p-ε p*Real.log (Q p R-y Y p R)) coreFilter (𝓝 (J Y)) := by
        simpa only [sub_zero] using E.sub logR
      filter_upwards [lim.eventually_const_lt lt,cut,posL] with p hit after lp
      have hp : 0<ρ p := div_pos ep lp
      let H := (fg p hp).some
      have turn : R<turnRadius (F p) (ε p) σ T := by
        rwa [coreTurn,core_turn_scaled zero ep lp H] at after
      exact hit.trans_le (finite_incoming_gap_bound H (ig p hp Y) (by simp [zero]) (sq_pos_of_pos hp) unit rp turn)
    · intro high above
      let W := slopeVariation g R
      have wn : 0≤W := slopeVariation_nonneg g rp.le
      let e := min δ ((high-J Y)/(2*(W+1)))
      have epos : 0<e := lt_min dp (div_pos (sub_pos.mpr above) (by linarith))
      have range : e≤δ := min_le_left ..
      have budget := (le_div_iff₀ (by linarith : 0<2*(W+1))).mp (min_le_right δ ((high-J Y)/(2*(W+1))))
      have near := (abs_le.mp (cappedInwardAction_height_lipschitz g smooth rp.le (Y+e) Y)).2
      change J (Y+e)-J Y≤ |Y-(Y+e)| * W at near
      rw [show Y-(Y+e)= -e by ring,abs_neg,abs_of_pos epos] at near
      have atK : J (Y+e)<high := by
        change e*(2*(W+1))≤high-J Y at budget
        nlinarith only [budget,near,epos,above,mul_nonneg epos.le wn]
      have cap : ∀ x≥R,Y+e≤q x := fun x hx => (add_le_add (le_refl Y) range).trans (beyond x hx)
      have energy := core_ray_energy_limit zero slope deg even top ep side rp cap weight
      have lim : Tendsto (fun p => rayEnergy (Q p) (y (Y+e) p) (ε p)-ε p*Real.log e) coreFilter (𝓝 (J (Y+e))) := by
        simpa only [zero_mul,sub_zero] using energy.sub (ne.mul_const (Real.log e))
      filter_upwards [lim.eventually_lt_const atK,posL] with p late lp
      have hp : 0<ρ p := div_pos ep lp
      have degree : (F p).natDegree=P.natDegree := tilt_degree (by omega) _
      have lead : 0<(F p).leadingCoeff := by
        change 0<(tilt P _).coeff (F p).natDegree; rwa [degree,tilt_coeff (by omega),coeff_natDegree]
      obtain ⟨K,tail⟩ := even_polynomial_tail degree even lead side
      have highb := finite_incoming_gap_upper (fg p hp).some (ig p hp Y) (ig p hp (Y+e))
        (by simp [F,zero]) (sq_pos_of_pos hp) unit (lt_add_of_pos_right _ epos) (half_pos lead)
        (by exact_mod_cast deg : (2:ℝ)<P.natDegree) tail
      rw [add_sub_cancel_left] at highb
      exact highb.trans_lt late
  apply (show Tendsto _ coreFilter (𝓝 (J Y)) by simpa only [sub_zero] using absRate.sub (scale_log ep)).congr'
  filter_upwards [posL] with p lp
  have hp := div_pos ep lp
  let H := (fg p hp).some
  have sp : 0<verticalScale η p.1 := div_pos (sq_pos_of_pos lp) ep
  have gap := (incoming_gap_identity (by simp [F,zero]) unit H (ig p hp Y)).1
  have eq : physicalIncomingGap P η σ T Y p=verticalScale η p.1*(b p-y Y p 0) := by
    rw [physicalIncomingGap,scaled_hit ep lp H]
    dsimp only [coreIncoming,y,coreRadialIncoming,ε,ρ]; ring
  rw [eq,Real.log_mul sp.ne' gap.ne']
  change -ε p*Real.log (b p-y Y p 0)-ε p*Real.log (verticalScale η p.1)= -ε p*_
  ring

end ClassicalLienard

