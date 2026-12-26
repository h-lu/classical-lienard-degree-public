module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreCutEnergy
import all ClassicalLienard.CoreEnvelope
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.CoreCapture

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private high_cut from ClassicalLienard.CoreEnvelope
open private normalized_graph from ClassicalLienard.QuadraticCore
open private core_tilt_bound from ClassicalLienard.CoreCapture

def rayEnergy (q y : ℝ → ℝ) (ε : ℝ) := ∫ x in Ioi (0:ℝ), ε^2*x/(q x-y x)^2

private theorem energy_integrable {q y : ℝ → ℝ} {ε c d K h : ℝ} (F : IncomingGraph q ε h y)
    (qc : Continuous q) (ep : 0≤ε) (cp : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d≤q x) :
    IntegrableOn (fun x => ε^2*x/(q x-y x)^2) (Ioi 0) := by
  apply ((F.transportDensity_integrable F qc.continuousOn ep cp hd tail).const_mul ε).congr
  exact .of_forall (fun x => by dsimp [inwardTransportDensity]; ring)

set_option maxHeartbeats 1000000 in
/-- As long as the physical upper flight has turned beyond the cut, its
gap from the incoming ray is at most the radial separation propagated
with the incoming ray's own energy. -/
theorem finite_incoming_gap_bound {P : ℝ[X]} {ε σ b T h R : ℝ} {y : ℝ → ℝ}
    (F : HalfFlight (field P ε) σ T b) (G : IncomingGraph (fun r => P.eval (σ*r)) ε h y)
    (zero : P.eval 0=0) (ep : 0<ε) (unit : σ*σ=1) (rp : 0<R) (past : R<turnRadius P ε σ T) :
    (∫ x in (0:ℝ)..R, ε^2*x/(P.eval (σ*x)-y x)^2)-ε*Real.log (P.eval (σ*R)-y R) ≤
      -ε*Real.log (b-y 0) := by
  let q := fun x => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have pos := (incoming_gap_identity zero unit F G).1
  obtain ⟨t,ti,tr,_⟩ := F.unique_turn zero ep
  rw [F.turnRadius_eq ep unit zero ti (sub_eq_zero.mp tr)] at past
  obtain ⟨z,Z,hit,_⟩ := F.inward_graph ep unit zero ti (sub_eq_zero.mp tr) past
  have Y := G.graph.mono (Icc_subset_Ici_self : Icc 0 R⊆Ici 0)
  have order (x : ℝ) (hx : x∈Icc 0 R) : y x<z x := by
    have sub : Icc 0 x ⊆ Icc 0 R := Icc_subset_Icc_right hx.2
    have t := (Z.mono sub).transport hx.1 qc.continuousOn (Y.mono sub)
    rw [hit] at t
    exact sub_pos.mp (t ▸ mul_pos pos (Real.exp_pos _))
  have transport := Z.transport rp.le qc.continuousOn Y
  rw [hit] at transport
  let mix := fun x => ε*x/((q x-z x)*(q x-y x))
  have log := congrArg Real.log transport
  rw [Real.log_mul pos.ne' (Real.exp_ne_zero _),Real.log_exp] at log
  have dm := qc.continuousOn.sub Z.continuous
  have dy := qc.continuousOn.sub Y.continuous
  have zn (x : ℝ) (hx : x∈Icc 0 R) : 0<q x-z x := sub_pos.mpr (Z.below x hx)
  have yn (x : ℝ) (hx : x∈Icc 0 R) : 0<q x-y x := sub_pos.mpr (Y.below x hx)
  have mc : ContinuousOn mix (Icc 0 R) := (continuousOn_const.mul continuousOn_id).div (dm.mul dy)
    (fun x hx => (mul_pos (zn x hx) (yn x hx)).ne')
  have own := (continuousOn_const (c:=ε^2)).mul (continuousOn_id (s:=Icc 0 R)) |>.div (dy.pow 2) (fun x hx => (sq_pos_of_pos (yn x hx)).ne')
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) rp.le (own.intervalIntegrable_of_Icc rp.le)
    (mc.intervalIntegrable_of_Icc rp.le |>.const_mul ε) (show ∀ x∈Icc 0 R, ε^2*x/(q x-y x)^2≤ε*mix x by
      intro x hx
      rw [show ε*mix x=ε^2*x/((q x-z x)*(q x-y x)) by dsimp [mix]; ring]
      apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hx.1) (mul_pos (zn x hx) (yn x hx))
      rw [sq]; exact mul_le_mul_of_nonneg_right (sub_le_sub_left (order x hx).le _) (yn x hx).le)
  change (∫ x in (0:ℝ)..R, ε^2*x/(q x-y x)^2)≤∫ x in (0:ℝ)..R, ε*mix x at cmp
  rw [intervalIntegral.integral_const_mul] at cmp
  change Real.log (z R-y R)=Real.log (b-y 0)+∫ x in (0:ℝ)..R, mix x at log
  have rr := right_mem_Icc.mpr rp.le
  have lg := Real.log_le_log (sub_pos.mpr (order R rr)) (sub_le_sub_right (Z.below R rr).le _)
  change (∫ x in (0:ℝ)..R, ε^2*x/(q x-y x)^2)-ε*Real.log (q R-y R)≤_
  linarith only [cmp,congrArg (ε*·) log,mul_le_mul_of_nonneg_left lg ep.le]

/-- A second prescribed entrance above h bounds the reference gap from
the other side. Both rays and the finite flight belong to one field. -/
theorem finite_incoming_gap_upper {P : ℝ[X]} {ε σ b T h k c d K : ℝ} {y z : ℝ → ℝ}
    (F : HalfFlight (field P ε) σ T b) (G : IncomingGraph (fun r => P.eval (σ*r)) ε h y)
    (Z : IncomingGraph (fun r => P.eval (σ*r)) ε k z)
    (zero : P.eval 0=0) (ep : 0<ε) (unit : σ*σ=1) (hk : h<k) (cp : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) :
    -ε*Real.log (b-y 0)≤rayEnergy (fun r => P.eval (σ*r)) z ε-ε*Real.log (k-h) := by
  let q := fun r => P.eval (σ*r)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have middle := (incoming_gap_identity zero unit F Z).1
  have lower (x : ℝ) (hx : 0≤x) := IncomingGraph.strict_order qc.continuousOn G Z hk hx
  have tr := Z.intercept_transport G qc.continuousOn ep.le cp hd tail
  have log := congrArg Real.log tr
  rw [Real.log_mul (sub_pos.mpr hk).ne' (Real.exp_ne_zero _),Real.log_exp] at log
  let f := inwardTransportDensity q z y ε
  have mix := (Z.transportDensity_integrable G qc.continuousOn ep.le cp hd tail).const_mul ε
  have own := energy_integrable Z qc ep.le cp hd tail
  have cmp := setIntegral_mono_on mix own (measurableSet_Ioi (a:=(0:ℝ))) (fun x hx => by
    have xm : 0<x := hx
    have gz := sub_pos.mpr (Z.graph.below x xm.le)
    have gy := sub_pos.mpr (G.graph.below x xm.le)
    change ε*(ε*x/((q x-z x)*(q x-y x)))≤ε^2*x/(q x-z x)^2
    rw [show ε*(ε*x/((q x-z x)*(q x-y x)))=ε^2*x/((q x-z x)*(q x-y x)) by ring]
    apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) xm.le) (sq_pos_of_pos gz)
    rw [sq]; exact mul_le_mul_of_nonneg_left (sub_le_sub_left (lower x xm.le).le _) gz.le)
  change (∫ x in Ioi (0:ℝ), ε*f x)≤rayEnergy q z ε at cmp
  rw [integral_const_mul] at cmp
  have lg := Real.log_le_log (sub_pos.mpr (lower 0 le_rfl)) (sub_le_sub_right (show z 0≤b by linarith only [middle]) (y 0))
  change Real.log (z 0-y 0)=Real.log (k-h)+ -(∫ x in Ioi (0:ℝ),f x) at log
  change -ε*Real.log (b-y 0)≤rayEnergy q z ε-ε*Real.log (k-h)
  linarith only [cmp,congrArg (ε*·) log,mul_le_mul_of_nonneg_left lg ep.le]

/-- The whole-ray incoming energy has the same limit as the finite
cut energy as soon as the cut lies beyond the last entrance root. -/
theorem core_ray_energy_limit {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y R : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (rp : 0<R)
    (past : ∀ x≥R, Y≤P.eval (σ*x)) (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    let ρ := fun p : CoreParameter => η/p.1
    let Q := fun (p : CoreParameter) x => (tilt P ((p.2:ℝ)*ρ p)).eval (σ*x)
    Tendsto (fun p => rayEnergy (Q p) (coreRadialIncoming P η σ Y p) ((ρ p)^2)) coreFilter
      (𝓝 (cappedInwardAction (fun x => P.eval (σ*x)) g Y R)) := by
  intro ρ Q
  let q := fun x => P.eval (σ*x)
  let c := P.leadingCoeff/2
  let d : ℝ := P.natDegree
  have cp : 0<c := half_pos top
  have hd : 2<d := by dsimp [d]; exact_mod_cast deg
  obtain ⟨A,ap,ra,tall,tail⟩ := high_cut deg even top side (|Y|+1) R
  change 2*abs (|Y|+1)≤c*A^d at tall
  change ∀ x≥A, c*x^d≤q x-x at tail
  have floor : ∀ x≥A, Y≤q x := fun x hx => past _ (ra.trans hx)
  have strict : Y<q A := by
    have h := tail A le_rfl
    rw [abs_of_pos (by positivity : 0 < |Y|+1)] at tall
    linarith only [tall,h,ap,le_abs_self Y,abs_nonneg Y]
  have far : 2*Y≤c*A^d := by
    rw [abs_of_pos (by positivity : 0 < |Y|+1)] at tall
    linarith only [tall,le_abs_self Y]
  have sm : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using (Polynomial.contDiff_aeval (𝕜:=ℝ) P 1)).comp
    (contDiff_const.mul contDiff_id)
  have action := core_cut_energy_limit zero slope deg even top ep side ap floor strict weight
  rw [capped_action_cut g sm rp.le ra past] at action
  let y := coreRadialIncoming P η σ Y
  let tailInt := fun p : CoreParameter => ∫ x in Ioi A, ((ρ p)^2)^2*x/(Q p x-y p x)^2
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have pos := (sc.eventually (eventually_gt_atTop (0:ℝ))).mono (fun p h => show 0<ρ p from div_pos ep h)
  have late : ∀ᶠ p in coreFilter, (∀ x≥A, c*x^d≤Q p x) ∧ IncomingGraph (Q p) ((ρ p)^2) Y (y p) := by
    filter_upwards [pos,small.eventually_le_const zero_lt_one] with p hp one
    refine ⟨?_,normalized_graph zero slope deg even top hp p.2.2 side Y⟩
    intro x hx
    have xp := ap.le.trans hx
    have dif := (abs_le.mp (core_tilt_bound P hp.le p.2.2 side xp)).1
    change -(ρ p*x)≤Q p x-q x at dif
    have shrink : ρ p*x≤x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right one xp
    linarith only [dif,tail x hx,shrink]
  have Qc (p : CoreParameter) : Continuous (Q p) := (tilt P ((p.2:ℝ)*ρ p)).continuous.comp (continuous_const.mul continuous_id)
  have lim : Tendsto tailInt coreFilter (𝓝 0) := by
    have major : Tendsto (fun p => 4*((ρ p)^2)^2/(c^2*(2*d-2))*A^(2-2*d)) coreFilter (𝓝 0) := by
      simpa using ((((small.pow 2).pow 2).const_mul 4).div_const (c^2*(2*d-2))).mul_const (A^(2-2*d))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds major
    all_goals filter_upwards [late] with p H
              have error := H.2.energy_tail (Qc p).continuousOn (sq_nonneg _) cp hd H.1 le_rfl ap le_rfl far
    · exact error.1
    · exact error.2
  apply (show Tendsto _ coreFilter (𝓝 _) by simpa only [add_zero] using action.add lim).congr'
  filter_upwards [late] with p H
  let f := fun x => ((ρ p)^2)^2*x/(Q p x-y p x)^2
  have int := energy_integrable H.2 (Qc p) (sq_nonneg _) cp hd H.1
  change (∫ x in (0:ℝ)..A,f x)+(∫ x in Ioi A,f x)=∫ x in Ioi (0:ℝ),f x
  rw [← Ioc_union_Ioi_eq_Ioi ap.le,intervalIntegral.integral_of_le ap.le]
  symm
  exact setIntegral_union (disjoint_left.mpr fun _ hx hr => hr.not_ge hx.2) measurableSet_Ioi
    (int.mono_set Ioc_subset_Ioi_self) (int.mono_set (fun _ hx => ap.trans hx))

end ClassicalLienard

