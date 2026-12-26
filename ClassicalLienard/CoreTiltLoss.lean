module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreIncomingAxis
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.CoreEnvelope

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private normalized_graph from ClassicalLienard.QuadraticCore

/-- Upper bound for the singular term from the linear part of the
profile. Only the frequency-scale lower axis intercept and a compact
Lipschitz bound on the actual profile enter the estimate. -/
theorem inverse_integral_on {q y : ℝ → ℝ} {ε R K C : ℝ} (G : InwardGraphOn q ε (Icc 0 (2*R)) y)
    (qc : Continuous q) (zero : q 0=0) (ep : 0<ε) (small : ε≤1) (Rlarge : ε≤R) (one : 1≤K)
    (cp : 0<C) (c1 : C≤1) (axis : C*ε≤ -y 0)
    (lip : ∀ x∈Icc 0 (2*R), ∀ z∈Icc 0 (2*R), |q z-q x|≤K*|z-x|) :
    let d := C*ε/(10*K)
    0≤(∫ x in (0:ℝ)..R, ε/(q x-y x)) ∧ (∫ x in (0:ℝ)..R, ε/(q x-y x)) ≤
      2*R/C+4*K*Real.log (R/d) := by
  intro d
  have rp := ep.trans_le Rlarge
  have sub : Icc 0 R⊆Icc 0 (2*R) := Icc_subset_Icc_right (by linarith only [rp])
  have kp := zero_lt_one.trans_le one
  have dp : 0<d := div_pos (mul_pos cp ep) (by positivity)
  have dR : d≤R := by
    apply (div_le_iff₀ (by positivity : 0<10*K)).mpr
    have product := mul_le_mul_of_nonneg_right c1 ep.le
    have height := mul_le_mul_of_nonneg_left (show 1≤10*K by linarith only [one]) rp.le
    linarith only [product,height,Rlarge]
  let f := fun x => ε/(q x-y x)
  have cont : ContinuousOn f (Icc 0 R) := continuousOn_const.div
    (qc.continuousOn.sub (G.continuous.mono sub))
    (fun x hx => (sub_pos.mpr (G.below x (sub hx))).ne')
  have positive (x : ℝ) (hx : x∈Icc 0 R) : 0<f x := div_pos ep (sub_pos.mpr (G.below x (sub hx)))
  refine ⟨intervalIntegral.integral_nonneg rp.le (fun x hx => (positive x hx).le),?_⟩
  have floor := radial_floor_on G ep small one rp (fun x hx z hz => by
    have close := lip x hx z ⟨hx.1.trans hz.1,hz.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at close
    exact (le_abs_self _).trans close)
  have gain (x : ℝ) (xp : 0<x) (xr : x≤R) : y x-y 0≤4*K*x := by
    have yc := G.continuous.mono ((Icc_subset_Icc_right xr).trans sub)
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope y (fun z => ε*z/(q z-y z)) xp yc
      (fun z hz => G.equation z (by rw [interior_Icc]; exact ⟨hz.1,hz.2.trans_le (xr.trans (by linarith only [rp]))⟩))
    rw [sub_zero] at eq
    apply (div_le_iff₀ xp).mp
    rw [← eq]
    apply (div_le_iff₀ (sub_pos.mpr (G.below u (sub ⟨hu.1.le,hu.2.le.trans xr⟩)))).mpr
    have lo := (div_le_iff₀ (by positivity : 0<4*K)).mp (floor u ⟨hu.1,hu.2.le.trans xr⟩)
    linarith only [lo]
  have near (x : ℝ) (hx : x∈Icc 0 d) : f x≤2/C := by
    have xR := hx.2.trans dR
    have rise : y x-y 0≤4*K*x := by
      rcases hx.1.eq_or_lt with e|p
      · simp [← e]
      · exact gain x p xR
    have delta := lip 0 ⟨le_rfl,by linarith only [rp]⟩ x ⟨hx.1,by linarith only [xR,rp]⟩
    rw [zero,sub_zero,sub_zero,abs_of_nonneg hx.1] at delta
    have tiny := (le_div_iff₀ (by positivity : 0<10*K)).mp hx.2
    have room : C*ε≤2*(q x-y x) := by linarith only [tiny,axis,(abs_le.mp delta).1,rise]
    apply (div_le_div_iff₀ (sub_pos.mpr (G.below x (sub ⟨hx.1,xR⟩))) cp).mpr
    linarith only [room]
  have away (x : ℝ) (hx : x∈Icc d R) : f x≤(4*K)*x⁻¹ := by
    have xp := dp.trans_le hx.1
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sub_pos.mpr (G.below x (sub ⟨xp.le,hx.2⟩))) xp).mpr
    have lo := (div_le_iff₀ (by positivity : 0<4*K)).mp (floor x ⟨xp,hx.2⟩)
    linarith only [lo]
  have first : IntervalIntegrable f volume 0 d := (cont.mono (Icc_subset_Icc_right dR)).intervalIntegrable_of_Icc dp.le
  have last : IntervalIntegrable f volume d R := (cont.mono (Icc_subset_Icc_left dp.le)).intervalIntegrable_of_Icc dR
  have invc : ContinuousOn (fun x : ℝ => 4*K*x⁻¹) (Icc d R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (dp.trans_le hx.1).ne'))
  have head := intervalIntegral.integral_mono_on (μ:=volume) dp.le first (continuous_const.intervalIntegrable ..) near
  have body := intervalIntegral.integral_mono_on (μ:=volume) dR last (invc.intervalIntegrable_of_Icc dR) away
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at head
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos dp rp] at body
  change (∫ x in (0:ℝ)..R,f x)≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals first last]
  have comp := mul_le_mul_of_nonneg_right dR (show 0≤2/C by positivity)
  convert! add_le_add (head.trans comp) body using 1
  ring

theorem incoming_inverse_integral {q y : ℝ → ℝ} {ε Y R K C : ℝ} (G : IncomingGraph q ε Y y)
    (qc : Continuous q) (zero : q 0=0) (ep : 0<ε) (small : ε≤1) (Rlarge : 1≤R) (one : 1≤K)
    (cp : 0<C) (c1 : C≤1) (axis : C*ε≤ -y 0)
    (lip : ∀ x∈Icc 0 (2*R), ∀ z∈Icc 0 (2*R), |q z-q x|≤K*|z-x|) :
    let d := C*ε/(10*K)
    0≤(∫ x in (0:ℝ)..R, ε/(q x-y x)) ∧ (∫ x in (0:ℝ)..R, ε/(q x-y x)) ≤
      2*R/C+4*K*Real.log (R/d) :=
  inverse_integral_on (G.graph.mono Icc_subset_Ici_self) qc zero ep small (small.trans Rlarge) one cp c1 axis lip

private theorem core_compact_lipschitz (P : ℝ[X]) (σ R : ℝ) :
    ∃ K≥(1:ℝ), ∀ ρ∈Icc (0:ℝ) 1, ∀ a∈Icc (-1:ℝ) 0, |σ|=1 →
      ∀ x∈Icc 0 (2*R), ∀ z∈Icc 0 (2*R),
      |(tilt P (a*ρ)).eval (σ*z)-(tilt P (a*ρ)).eval (σ*x)|≤K*|z-x| := by
  let q := fun x : ℝ => P.eval (σ*x)
  have smooth : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using (Polynomial.contDiff_aeval (𝕜:=ℝ) P 1)).comp (contDiff_const.mul contDiff_id)
  obtain ⟨L,lip⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s:=Icc 0 (2*R)) one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨L+1,by linarith only [L.coe_nonneg],?_⟩
  intro ρ hρ a ha unit x hx z hz
  have cmp := lip.dist_le_mul z hz x hx
  simp only [Real.dist_eq] at cmp
  have co : |a*ρ*σ|≤1 := by
    rw [abs_mul,abs_mul,unit,mul_one,abs_of_nonneg hρ.1]
    exact (mul_le_mul (abs_le.mpr ⟨ha.1,ha.2.trans zero_le_one⟩) hρ.2 hρ.1 zero_le_one).trans_eq (one_mul _)
  have id : (tilt P (a*ρ)).eval (σ*z)-(tilt P (a*ρ)).eval (σ*x) = (q z-q x)+(a*ρ*σ)*(z-x) := by
    simp [tilt,q]; ring
  rw [id]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add cmp (by simpa only [one_mul] using mul_le_mul_of_nonneg_right co (abs_nonneg (z-x)))

/-- The extra divergence from the allowed linear tilt tends to zero,
including at the axis. The entrance height may vary arbitrarily with
the scale and tilt. -/
theorem core_incoming_tilt_loss {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ R : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (Rlarge : 1≤R) (Y : CoreParameter → ℝ) :
    let ρ := fun p : CoreParameter => η/p.1
    let q := fun (p : CoreParameter) x => (tilt P ((p.2:ℝ)*ρ p)).eval (σ*x)
    Tendsto (fun p : CoreParameter => ρ p*(∫ x in (0:ℝ)..R, (ρ p)^2/(q p x-coreRadialIncoming P η σ (Y p) p x)))
      coreFilter (𝓝 0) := by
  intro ρ q
  obtain ⟨K,one,bounds⟩ := core_compact_lipschitz P σ R
  obtain ⟨c,cp,axis⟩ := core_incoming_axis_floor zero slope
  let C := min c 1
  have Cpos : 0<C := lt_min cp zero_lt_one
  have kp := zero_lt_one.trans_le one
  let D := C/(10*K)
  have dp : 0<D := div_pos Cpos (by positivity)
  have rp := zero_lt_one.trans_le Rlarge
  have unit : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have pos := (sc.eventually (eventually_gt_atTop (0:ℝ))).mono (fun p hp => show 0<ρ p from div_pos ep hp)
  have log := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  have log0 : Tendsto (fun p => Real.log (ρ p)*ρ p) coreFilter (𝓝 0) := by simpa only [Real.rpow_one,Function.comp_def] using log
  let M := 2*R/C+4*K*(Real.log R-Real.log D)
  have lim : Tendsto (fun p => ρ p*M-(Real.log (ρ p)*ρ p)*(8*K)) coreFilter (𝓝 0) := by
    simpa only [zero_mul,sub_zero] using (small.mul_const M).sub (log0.mul_const (8*K))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) (h:=fun p => ρ p*M-(Real.log (ρ p)*ρ p)*(8*K)) tendsto_const_nhds lim
  all_goals
    filter_upwards [pos,small.eventually_le_const zero_lt_one] with p hp h1
    have G := normalized_graph zero slope deg even top hp p.2.2 side (Y p)
    change IncomingGraph (q p) ((ρ p)^2) (Y p) (coreRadialIncoming P η σ (Y p) p) at G
    have floor := axis (ρ p) ⟨hp,h1⟩ p.2 p.2.2 σ side (Y p) _ G
    have qc : Continuous (q p) := (tilt P ((p.2:ℝ)*ρ p)).continuous.comp (continuous_const.mul continuous_id)
    have bound := incoming_inverse_integral G qc (by simp [q,zero]) (sq_pos_of_pos hp)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hp.le,h1] : (ρ p)^2≤1) Rlarge one Cpos (min_le_right ..)
      ((mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg (ρ p))).trans floor)
      (bounds (ρ p) ⟨hp.le,h1⟩ p.2 p.2.2 unit)
  · exact mul_nonneg hp.le bound.1
  · apply (mul_le_mul_of_nonneg_left bound.2 hp.le).trans_eq
    rw [show C*(ρ p)^2/(10*K)=D*(ρ p)^2 by dsimp [D]; ring,Real.log_div rp.ne' (mul_pos dp (sq_pos_of_pos hp)).ne',
      Real.log_mul dp.ne' (sq_pos_of_pos hp).ne',Real.log_pow]
    dsimp only [M]; ring

end ClassicalLienard

