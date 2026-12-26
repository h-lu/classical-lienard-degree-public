module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.GapScale
public import ClassicalLienard.CapUniformRatio
public import SparseLienard.SmoothCompactBounds

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential turnRadius chart radialChart
set_option maxHeartbeats 1100000

/-- At either degree gap, the error in the absolute log deficit is
little-o of the signed odd perturbation, uniformly in both controls.
The action is evaluated on the complete moving radial polynomial. -/
theorem uniform_absolute_action {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m)
    (jm : j < m) (jp : 1<j) (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0)
    (focus : |P.derivative.eval 0|<2) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := chart P m j b R⁻¹ w
      let ε := (R/R^m)^2
      let Q := radialChart P m j b σ R⁻¹ w
      let g := Q.derivative.divX
      ∀ G : RegularCrest Q D.left D.cut, ∀ z∈Icc D.left D.cut, ∀ S : DescendingMark F ε σ H z,
        D.buffer≤turnRadius F ε σ S.reference → turnRadius F ε σ S.reference≤D.cut →
        ε≤turnPotential F ε σ S.reference-turnPotential F ε σ S.upper →
        R^(m-j)*|-ε*Real.log (S.reference-S.upper)-slopeIntegral g g G.radius z|<η := by
  let E := crest m P.leadingCoeff
  have ⟨rise,_,peak,_⟩ := crest_geometry (m:=m) (by omega) cp
  have pp : 0<E 1 := by rw [show E 1=2*P.leadingCoeff/((m:ℝ)+2) from peak]; positivity
  have strict := rise (show (1/2:ℝ)∈Icc 0 1 by norm_num) (right_mem_Icc.mpr zero_le_one) (by norm_num : (1/2:ℝ)<1)
  let δ := (E 1-E (1/2))/4
  let low := E 1/2
  have dp : 0<δ := div_pos (sub_pos.mpr strict) (by norm_num)
  have lp : 0<low := half_pos pp
  have dc := (D.interval.trans D.separated).trans D.finite
  have cc := (zero_lt_one.trans D.beyond).trans dc
  let box := Icc (-M) M ×ˢ Icc (-M) M
  have kc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have compact := (isCompact_Icc (a:=-(1:ℝ)) (b:=1)).prod kc
  have sm := radialChart_smooth P m j b σ
  obtain ⟨L,bounds⟩ := sm.derivPoly.divXPoly.compact_variation (K:=Icc (-(1:ℝ)) 1 ×ˢ box) compact cc.le
  obtain ⟨U,up,global⟩ := sm.compact_eval_bound (K:=Icc (-(1:ℝ)) 1 ×ˢ box) compact 0 D.cut
  let top := U+D.cut
  let Z := H+top
  let C := D.cut
  let K := C*L+2*(Z/(1/2)+(1/2)/δ+C*L)+(L:ℝ)^2+4+Real.log (max 1 (C^2/2))+
    (|Real.log (low/2)|+|Real.log top|)
  have fast : Tendsto (fun R : ℝ => K/R^(j-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  let tol := min (min δ low) (-H-E D.cut)
  have tolP : 0<tol := lt_min (lt_min dp lp) (sub_pos.mpr D.barrier)
  filter_upwards [chart_uniform degree jm even b M D.cut tolP,fast.eventually_lt_const ep,eventually_ge_atTop (1:ℝ)] with R close tiny big
  intro w hw F ε Q g G z hz S later stop long
  have rp := zero_lt_one.trans_le big
  have powp := pow_pos rp m
  have epsPos := sq_pos_of_pos (div_pos rp powp)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have ri : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big⟩
  have f := chart_focus degree jm zero focus rp b w
  have small : R/R^m≤1 := (div_le_one powp).mpr (by
    rw [show R^m=R^(m-1)*R by rw [← pow_succ]; congr 1; omega]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ big (n:=m-1)) rp.le)
  have sqr : Real.sqrt ε=R/R^m := Real.sqrt_sq (div_pos rp powp).le
  have eps1 : ε≤1 := by exact (sq_le_sq₀ (div_pos rp powp).le zero_le_one).mpr small |>.trans_eq (one_pow _)
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := radialChart_eval ..
  have closeQ (x : ℝ) (hx : x∈Icc 0 C) : |Q.eval x-E x|<tol := by
    simpa only [Q,radialChart_eval] using close w hw σ side x hx
  have high1 := abs_lt.mp (closeQ 1 ⟨zero_le_one,(D.beyond.trans dc).le⟩)
  have lowQ : low≤Q.eval 1 := by
    have smallT : tol≤low := (min_le_left ..).trans (min_le_right ..)
    dsimp only [low] at smallT ⊢; linarith only [high1.1,smallT]
  have axis (x : ℝ) (hx : x∈Icc 0 (1/2)) : Q.eval x+δ≤Q.eval (2*(1/2)) := by
    rw [show (2:ℝ)*(1/2)=1 by norm_num]
    have xc := hx.2.trans (by norm_num : (1/2:ℝ)≤1)
    have near := (abs_lt.mp (closeQ x ⟨hx.1,xc.trans (D.beyond.trans dc).le⟩)).2
    have inc := rise.monotoneOn ⟨hx.1,xc⟩ (show (1/2:ℝ)∈Icc 0 1 by norm_num) hx.2
    change E x≤E (1/2) at inc
    have ed : 4*δ=E 1-E (1/2) := by dsimp only [δ]; ring
    have st : tol≤δ := (min_le_left ..).trans (min_le_left ..)
    linarith only [near,inc,high1.1,ed,st,dp]
  have barrier : Q.eval C< -H := by
    have e := (abs_lt.mp (closeQ C (right_mem_Icc.mpr cc.le))).2
    linarith only [e,(min_le_right (min δ low) (-H-E C) : tol≤ -H-E C)]
  have hk := S.refFlight.launch_bounds_at_turn (C:=C) (L:=low) (V:=U) epsPos unit f.1 (p:=1) zero_lt_one
    ((D.beyond.trans (D.interval.trans D.separated)).trans_le later) stop (lowQ.trans_eq (coord 1))
    (fun x hx => (le_abs_self _).trans (show |F.eval (σ*x)|≤U from by rw [← coord]; exact global (R⁻¹,w) ⟨ri,hw⟩ x hx))
  have ht : S.reference≤top := hk.2.trans (by dsimp only [top]; rw [sqr]; linarith only [mul_le_mul_of_nonneg_right small cc.le])
  have base := bounds (R⁻¹,w) ⟨ri,hw⟩
  have far : 2*(1/2:ℝ)<z := by linarith only [D.beyond,hz.1]
  have est := marked_absolute_rate S G epsPos unit f.1 f.2 coord barrier (by norm_num : (0:ℝ)<1/2) far hz.1 hz.2 dp axis L.coe_nonneg base ht stop long
  have jet := Q.hasDerivAt (0:ℝ); rw [funext coord] at jet
  have deriv : Q.derivative.eval 0=σ*F.derivative.eval 0 := by
    convert! jet.unique ((F.hasDerivAt _).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul σ)) using 1
    simp; ring
  have linear : |Q.derivative.eval 0|≤2*Real.sqrt ε := by
    rw [deriv,abs_mul,show |σ|=1 by rcases side with rfl|rfl <;> norm_num,one_mul]; exact f.2.le
  have raw := ordinary_gap_error epsPos eps1 S.flight.upper_pos S.upper_lt lp hk.1 ht cc.le L.coe_nonneg (by norm_num : (0:ℝ)<1/2)
    dp (show 0≤Z by dsimp [Z,top]; linarith only [hp,up,cc]) linear est
  have id : R^(m-j)*(K*Real.sqrt ε)=K/R^(j-1) := by
    rw [sqr,show R^m=R^(m-j)*(R^(j-1)*R) by rw [← pow_succ,← pow_add]; congr 1; omega]; field_simp
  exact ((mul_le_mul_of_nonneg_left raw (pow_pos rp (m-j)).le).trans_eq id).trans_lt tiny

end ClassicalLienard.Cap

