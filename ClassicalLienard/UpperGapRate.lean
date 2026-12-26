module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CompactInwardCost
public import ClassicalLienard.MovingLaplace
public import ClassicalLienard.RetainedIncoming
public import SparseLienard.CompactTurnRate
import all ClassicalLienard.CoreCapture
import all ClassicalLienard.QuadraticCore
import all ClassicalLienard.IncomingGapRate
import all ClassicalLienard.CoreCutEnergy
import all ClassicalLienard.CoreEnvelope

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology NNReal
attribute [local irreducible] field lowerHit turnPotential
open private normalized_flight core_turn_scaled from ClassicalLienard.CoreCapture
open private normalized_graph from ClassicalLienard.QuadraticCore
open private scaled_hit scale_log from ClassicalLienard.IncomingGapRate
open private frequency_log from ClassicalLienard.CoreCutEnergy

/-- A first, rising and transverse crossing of one radial height. -/
structure FirstCrossing (P : ℝ[X]) (σ h r : ℝ) : Prop where
  radius : 0<r
  hit : P.eval (σ*r)=h
  before : ∀ x∈Ico 0 r, P.eval (σ*x)<h
  slope : 0<σ*P.derivative.eval (σ*r)

def physicalUpperGap (P : ℝ[X]) (η σ T Y : ℝ) (p : CoreParameter) :=
  let F := field (quadraticCore P η p.1 p.2) 1
  let S := verticalScale η p.1
  lowerHit F σ (S*Y)-lowerHit F σ (S*T)

private theorem compact_action_lip {q : ℝ → ℝ} (g : ℝ[X]) {R : ℝ} (rp : 0≤R)
    (sm : ContDiff ℝ 1 q) (d : ∀ x, HasDerivAt q (x*g.eval x) x) :
    ∃ K≥(0:ℝ), ∀ u∈Icc 0 (R^2/2), ∀ v∈Icc 0 (R^2/2),
      |turnInwardAction q g u-turnInwardAction q g v|≤K*|u-v| := by
  obtain ⟨M,cap⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 R) g.continuous.continuousOn
  let L : ℝ≥0 := ⟨|M|+|g.eval 0|+∫ x in (0:ℝ)..R, |g.derivative.eval x|,
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (intervalIntegral.integral_nonneg rp (fun _ _ => abs_nonneg _))⟩
  have co : (L:ℝ)=|M|+|g.eval 0|+∫ x in (0:ℝ)..R, |g.derivative.eval x| := rfl
  have bd (x : ℝ) (hx : x∈Icc 0 R) : |g.eval x|≤ L := by
    have cmp := (cap x hx).trans (le_abs_self M)
    rw [Real.norm_eq_abs] at cmp
    exact cmp.trans (by rw [co]; linarith only [abs_nonneg (g.eval 0),intervalIntegral.integral_nonneg (μ:=volume) rp (fun x _ => abs_nonneg (g.derivative.eval x))])
  have variation (x : ℝ) (hx : x∈Icc 0 R) : |g.eval 0|+(∫ s in (0:ℝ)..x, |g.derivative.eval s|)≤L := by
    have cmp := intervalIntegral.integral_mono_interval (μ:=volume) (le_refl (0:ℝ)) hx.1 hx.2
      (Eventually.of_forall fun s => abs_nonneg (g.derivative.eval s)) (g.derivative.continuous.abs.intervalIntegrable 0 R)
    rw [co]; linarith only [cmp,abs_nonneg M]
  let K : ℝ≥0 := 2*L^2
  have lip := turnInwardAction_lipschitz g rp L sm d bd variation
  exact ⟨K,K.coe_nonneg,fun u hu v hv => lip.dist_le_mul u hu v hv⟩

set_option maxHeartbeats 2400000 in
/-- Upper-gap logarithmic rate in radial coordinates. The action is
attained at a tail minimum reached between the two first crossings.
For a trapped upper launch this can be a later local minimum. -/
theorem core_upper_gap_rate {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y T a b v : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (A : FirstCrossing P σ Y a) (B : FirstCrossing P σ T b)
    (av : a≤v) (vb : v≤b) (floor : ∀ x≥a, P.eval (σ*v)≤P.eval (σ*x))
    (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalUpperGap P η σ T Y p)) coreFilter
      (𝓝 (inwardAction (fun x => P.eval (σ*x)) g v)) := by
  let q := fun x => P.eval (σ*x)
  let ρ := fun p : CoreParameter => η/p.1
  let ε := fun p => (ρ p)^2
  let Q := fun p : CoreParameter => tilt P ((p.2:ℝ)*ρ p)
  let U := fun h (p : CoreParameter) => turnPotential (Q p) (ε p) σ h
  let hit := fun h (p : CoreParameter) => lowerHit (field (Q p) (ε p)) σ h
  let V := fun p => ((hit T p)^2-(hit Y p)^2)/(2*ε p)
  let I := turnInwardAction q g
  let W := inwardAction q g v
  let sum := fun p => -(hit T p+hit Y p)
  have ap := A.radius
  have bp := B.radius
  have ab : a<b := by
    by_contra! ba
    rcases ba.eq_or_lt with eq|lt
    · exact yt.ne ((A.hit.symm.trans (congrArg (fun x => P.eval (σ*x)) eq.symm)).trans B.hit)
    · exact yt.asymm (B.hit ▸ A.before b ⟨bp.le,lt⟩)
  let R := b+1
  have bR : b<R := by dsimp [R]; linarith
  have rp := bp.trans bR
  have vp := ap.trans_le av
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have nz : σ≠0 := fun z => by simp [z] at unit
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have e0 : Tendsto ε coreFilter (𝓝 0) := by simpa [ε] using small.pow 2
  have posL := sc.eventually (eventually_gt_atTop (0:ℝ))
  have pos := posL.mono (fun p lp => show 0<ρ p from div_pos ep lp)
  have es := pos.mono (fun p h => sq_pos_of_pos h)
  have flight (p : CoreParameter) (hp : 0<ρ p) (h : ℝ) (positive : 0<h) :
      Nonempty (HalfFlight (field (Q p) (ε p)) σ h (hit h p)) := by
    obtain ⟨b,⟨F⟩⟩ := normalized_flight zero slope deg even top hp p.2.2 side positive
    change Nonempty (HalfFlight _ σ h (lowerHit _ σ h)); rw [lowerHit_eq F]; exact ⟨F⟩
  have uLim {h r : ℝ} (hp : 0<h) (first : FirstCrossing P σ h r) :
      Tendsto (U h) coreFilter (𝓝 (r^2/2)) := by
    have capt := core_turn_capture zero slope deg even top ep side hp first.radius first.hit first.before first.slope
    apply ((capt.pow 2).div_const 2).congr'
    filter_upwards [posL,pos] with p lp pr
    let F := (flight p pr h hp).some
    have eq := F.turnRadius_sq (sq_pos_of_pos pr) (by simp [Q,zero])
    change coreTurn P η σ h p^2/2=U h p
    rw [coreTurn,core_turn_scaled zero ep lp F]
    exact (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr (eq.trans (mul_comm ..))
  have aLim := uLim yp A
  have bLim := uLim (yp.trans yt) B
  have sm : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) P 1).comp
    (contDiff_const.mul contDiff_id)
  have dq (x : ℝ) : HasDerivAt q (x*g.eval x) x := by
    rw [weight]; convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; ring
  obtain ⟨K,kp,lip⟩ := compact_action_lip g rp.le sm dq
  have interval : a^2/2<b^2/2 := by nlinarith only [sq_lt_sq' (by linarith only [ap,bp]) ab]
  have range : b^2/2<R^2/2 := by nlinarith only [sq_lt_sq' (by linarith only [rp,bp]) bR]
  have amin : 0≤a^2/2 := by positivity
  have vMem : v^2/2 ∈ Icc (a^2/2) (b^2/2) := ⟨by linarith only [pow_le_pow_left₀ ap.le av 2],by linarith only [pow_le_pow_left₀ vp.le vb 2]⟩
  have val : I (v^2/2)=W := by dsimp [I,turnInwardAction,W]; rw [show 2*(v^2/2)=v^2 by ring,Real.sqrt_sq vp.le]
  have low := ordinary_minimum_eq_capped g sm dq ap.le av floor
  have least (s : ℝ) (hs : s∈Icc (a^2/2) (b^2/2)) : I (v^2/2)≤I s := by
    have sr := Real.sq_sqrt (show 0≤2*s by linarith only [amin.trans hs.1])
    have ar : a≤Real.sqrt (2*s) := (sq_le_sq₀ ap.le (Real.sqrt_nonneg _)).mp (by linarith only [sr,hs.1])
    rw [val]; exact low.1.le.trans (low.2 _ ar)
  let d := a/4
  have dp : 0<d := div_pos ap (by norm_num)
  have da : 2*d<a := by dsimp [d]; linarith only [ap]
  have room : (2*d)^2/2<a^2/2 := by nlinarith only [sq_lt_sq' (by linarith only [dp,ap]) da]
  obtain ⟨E,cost0,cost⟩ := compact_core_inward_cost zero slope deg even top ep side dp rp.le T weight
  have data : ∀ᶠ p in coreFilter, 0≤U Y p ∧ U T p≤R^2/2 ∧
      ∃ J : ℝ → ℝ, ContinuousOn J (Icc (U Y p) (U T p)) ∧
        (∀ u∈Icc (U Y p) (U T p), |ε p*J u-I u|≤E p) ∧ V p=∫ u in U Y p..U T p, Real.exp (-J u) := by
    filter_upwards [cost,pos,aLim.eventually_const_lt room,bLim.eventually_le_const range] with p work hp left right
    have q0 : (Q p).eval 0=0 := by simp [Q,zero]
    obtain ⟨_,J,jc,actual,ident⟩ := squared_deficit_integral (sq_pos_of_pos hp) nz q0 yt
      (fun h (hmem : h∈Icc Y T) => flight p hp h (yp.trans_le hmem.1))
    have un : 0≤U Y p := by linarith only [left,sq_nonneg (2*d)]
    refine ⟨un,right,J,jc,?_,?_⟩
    · intro u hu
      obtain ⟨h,ih,F,t,it,turn,pot,jval⟩ := actual u hu
      let r := σ*F.path t 0
      have rr : 0<r := F.side t it
      have sq : r^2=2*u := by dsimp only [r]; rw [mul_pow,sq σ,unit,one_mul,← pot]; ring
      have smallR : 2*d<r := (sq_lt_sq₀ (by linarith only [dp]) rr.le).mp (by linarith only [left,hu.1,sq])
      have bigR : r≤R := (sq_le_sq₀ rr.le rp.le).mp (by linarith only [right,hu.2,sq])
      have estimate := work h _ F t ih.2 it turn smallR bigR
      have sqr : Real.sqrt (2*u)=r := by rw [← sq,Real.sqrt_sq rr.le]
      simpa only [I,turnInwardAction,sqr,jval] using estimate
    · change ((hit T p)^2-(hit Y p)^2)/(2*ε p)=_
      rw [← div_div,ident,mul_div_cancel_left₀ _ (sq_pos_of_pos hp).ne']
  have rate := moving_laplace_rate interval amin range.le vMem kp lip least es e0 aLim bLim cost0 data
  change Tendsto (fun p => -ε p*Real.log (V p)) coreFilter (𝓝 (I (v^2/2))) at rate
  rw [val] at rate
  obtain ⟨C,cp,axis⟩ := core_axis_floor_on zero slope
  have m := (core_incoming_envelope zero slope deg even top ep side (Y:=0) (A:=0)).tendsto_at (by simp : (0:ℝ)∈Icc 0 0)
  let m0 := cappedTailMinimum q 0 0
  have below : m0-1 < m0 := by linarith
  have sumLog : Tendsto (fun p => ε p*Real.log (sum p)) coreFilter (𝓝 0) := by
    apply frequency_log small pos cp (B:=2*(1-m0))
    · filter_upwards [pos,small.eventually_le_const zero_lt_one,small.eventually_lt_const (by linarith only [dp] : 0<2*d),
        aLim.eventually_const_lt room] with p hp one tiny lower
      let F := (flight p hp Y yp).some
      let Z := (flight p hp T (yp.trans yt)).some
      have q0 : (Q p).eval 0=0 := by simp [Q,zero]
      obtain ⟨t,tm,tr,_⟩ := F.unique_turn q0 (sq_pos_of_pos hp)
      have turn := sub_eq_zero.mp tr
      have potential := F.turnPotential_eq (sq_pos_of_pos hp) q0 tm turn
      have sqr : (σ*F.path t 0)^2=2*(U Y p) := by rw [mul_pow,sq σ,unit,one_mul,show U Y p=_ from potential]; ring
      have far : 2*d<σ*F.path t 0 := (sq_lt_sq₀ (by linarith only [dp]) (F.side _ tm).le).mp (by linarith only [sqr,lower])
      obtain ⟨y,G,hitY,_⟩ := F.inward_graph (sq_pos_of_pos hp) unit q0 tm turn (tiny.trans far)
      have bound := axis _ ⟨hp,one⟩ p.2 p.2.2 σ side y G
      rw [hitY] at bound
      dsimp only [sum]; linarith only [bound,Z.lower_neg]
    · filter_upwards [pos,m.eventually_const_lt below] with p hp mlo
      have q0 : (Q p).eval 0=0 := by simp [Q,zero]
      have G := normalized_graph zero slope deg even top hp p.2.2 side 0
      have ord (h : ℝ) (high : 0<h) := (incoming_gap_identity q0 unit (flight p hp h high).some G).1
      have e1 := ord Y yp
      have e2 := ord T (yp.trans yt)
      change 0<hit Y p-coreRadialIncoming P η σ 0 p 0 at e1
      change 0<hit T p-coreRadialIncoming P η σ 0 p 0 at e2
      change m0-1<coreRadialIncoming P η σ 0 p 0 at mlo
      dsimp only [sum]; linarith only [e1,e2,mlo]
  have normLog : Tendsto (fun p => ε p*Real.log (2*ε p)) coreFilter (𝓝 0) := by
    apply frequency_log small pos (by norm_num : 0<(2:ℝ)) (.of_forall (fun _ => le_rfl))
    exact (show Tendsto (fun p => 2*ε p) coreFilter (𝓝 0) by simpa using e0.const_mul 2).eventually_le_const zero_lt_one
  apply (show Tendsto _ coreFilter (𝓝 W) by simpa only [sub_zero,add_zero] using ((rate.sub normLog).add sumLog).sub (scale_log ep)).congr'
  filter_upwards [pos,posL] with p hp lp
  let F := (flight p hp Y yp).some
  let G := (flight p hp T (yp.trans yt)).some
  have plus := sub_pos.mpr (strict_hit_of_launch (sq_pos_of_pos hp) unit F G yt)
  have sp : 0<sum p := neg_pos.mpr (add_neg G.lower_neg F.lower_neg)
  have εp : 0<ε p := sq_pos_of_pos hp
  have two : 0<2*ε p := by positivity
  have S : 0<verticalScale η p.1 := div_pos (sq_pos_of_pos lp) ep
  have id : V p=(hit Y p-hit T p)*sum p/(2*ε p) := by dsimp [V,sum]; ring
  have physical : physicalUpperGap P η σ T Y p=verticalScale η p.1*(hit Y p-hit T p) := by
    dsimp only [physicalUpperGap]
    rw [scaled_hit ep lp F,scaled_hit ep lp G,mul_sub]
  rw [physical,id,Real.log_div (mul_pos plus sp).ne' two.ne',Real.log_mul plus.ne' sp.ne',Real.log_mul S.ne' plus.ne']
  change -ε p*(_+_-_)-ε p*_+ε p*_-ε p*_= -ε p*(_+_)
  ring

end ClassicalLienard

