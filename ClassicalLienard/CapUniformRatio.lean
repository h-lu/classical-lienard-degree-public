module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MarkedRatio
public import SparseLienard.UniformPolynomialDescent

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
attribute [local irreducible] field turnRadius turnPotential chart radialChart lowerHit
set_option maxHeartbeats 1200000

/-- One constant controls the unscaled log ratio for arbitrary two
turns between the descent cuts, for every control pair in the box. -/
theorem uniform_marked_ratio {P : ℝ[X]} {m j : ℕ} (zero : P.eval 0=0) (degree : P.natDegree=m)
    (cp : 0<P.leadingCoeff) (even : Even m) (gm : 2 < m) (jm : j < m) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∃ K≥(0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := chart P m j b R⁻¹ w
      let Q := radialChart P m j b σ R⁻¹ w
      let ε := (R/R^m)^2
      ∀ z∈Icc D.left D.right, ∀ z₀∈Icc D.left D.right, ∀ (S : DescendingMark F ε σ H z) (S₀ : DescendingMark F ε σ H z₀),
        D.buffer≤turnRadius F ε σ S.reference → turnRadius F ε σ S.reference≤D.cut →
        |Real.log ((S.reference-S.upper)/(S₀.reference-S₀.upper))+
          (∫ u in z₀^2/2..z^2/2, (potentialFall Q u)^2)/ε|≤K := by
  let E := crest m P.leadingCoeff
  have ⟨rise,_,peak,_⟩ := crest_geometry (m:=m) (by omega) cp
  have pp : 0<E 1 := by rw [show E 1=2*P.leadingCoeff/((m:ℝ)+2) from peak]; positivity
  have strict := rise (show (1/2:ℝ)∈Icc 0 1 by norm_num) (right_mem_Icc.mpr zero_le_one) (by norm_num : (1/2:ℝ)<1)
  let δ := (E 1-E (1/2))/4
  let low := E 1/2
  have dp : 0<δ := div_pos (sub_pos.mpr strict) (by norm_num)
  have lp := half_pos pp
  let tol := min δ low
  let box := Icc (-M) M ×ˢ Icc (-M) M
  have kc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have compact := (isCompact_Icc (a:=-(1:ℝ)) (b:=1)).prod kc
  let sm := radialChart_smooth P m j b σ
  obtain ⟨U,up,Umax⟩ := sm.compact_eval_bound compact 0 D.cut
  obtain ⟨A,ap,first⟩ := sm.derivPoly.compact_eval_bound compact (1/2) D.cut
  obtain ⟨V,vp,second⟩ := sm.derivPoly.derivPoly.compact_eval_bound compact (1/2) D.cut
  have dc := (D.interval.trans D.separated).trans D.finite
  have cc := (zero_lt_one.trans D.beyond).trans dc
  obtain ⟨N,np,fall⟩ := sm.derivPoly.uniform_falling (E:=(crestPolynomial m P.leadingCoeff).derivative) kc
    (fun w => by rw [radialChart_zero degree jm even b σ side]) dc.le (fun x hx => by
      rw [crestPolynomial_first (by omega)]
      have xp := D.beyond.trans_le hx.1
      have pos := zero_lt_one.trans xp
      have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact mul_neg_of_pos_of_neg pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos mp cp) (pow_pos pos _))
        (sub_neg.mpr (one_lt_pow₀ xp (by decide)))))
  let top := U+D.cut
  let K := ratioError (A/(1/2)) (N/D.cut) (V/(1/2)^2+A/(1/2)^3) ((D.right^2-D.left^2)/2) low top+
    Real.log (top/low)+1/δ^2*((1/2)^2/2)
  have speed : Tendsto (fun R : ℝ => 1/R^(m-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have eps : Tendsto (fun R : ℝ => (R/R^m)^2) atTop (𝓝 0) := by
    apply (show Tendsto (fun R : ℝ => (1/R^(m-1))^2) atTop (𝓝 0) by simpa using speed.pow 2).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    rw [show R^m=R^(m-1)*R by rw [← pow_succ]; congr 1; omega]; field_simp
  refine ⟨max 0 K,le_max_left ..,?_⟩
  filter_upwards [chart_uniform degree jm even b M D.cut (lt_min dp lp),tendsto_inv_atTop_zero.eventually fall,
    eps.eventually_le_const D.gap_pos,eps.eventually_le_const zero_lt_one,eventually_ge_atTop (1:ℝ)] with R close falls room small big
  intro w hw F Q ε z hz z₀ hz₀ S S₀ later stop
  have rp := zero_lt_one.trans_le big
  have ri : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big⟩
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have fz : F.eval 0=0 := by simp [F,chart_eq_rescaled degree jm rp,zero]
  have closeQ (x : ℝ) (hx : x∈Icc 0 D.cut) : |Q.eval x-E x|<tol := by
    simpa only [Q,radialChart_eval] using close w hw σ side x hx
  have high1 := abs_lt.mp (closeQ 1 ⟨zero_le_one,(D.beyond.trans dc).le⟩)
  have lowQ : low≤Q.eval 1 := by dsimp only [tol,low] at high1 ⊢; linarith only [high1.1,min_le_right δ (E 1/2)]
  have axis (x : ℝ) (hx : x∈Icc 0 (1/2)) : Q.eval x+δ≤Q.eval 1 := by
    have hc : x≤1 := hx.2.trans (by norm_num)
    have near := (abs_lt.mp (closeQ x ⟨hx.1,hc.trans (D.beyond.trans dc).le⟩)).2
    have inc := rise.monotoneOn ⟨hx.1,hc⟩ (show (1/2:ℝ)∈Icc 0 1 by norm_num) hx.2
    change E x≤E (1/2) at inc
    have ed : 4*δ=E 1-E (1/2) := by dsimp only [δ]; ring
    linarith only [near,inc,high1.1,ed,(min_le_left δ low : tol≤δ),dp]
  have epsPos := sq_pos_of_pos (div_pos rp (pow_pos rp m))
  have sqrtSmall : Real.sqrt ε≤1 := Real.sqrt_le_one.mpr small
  have hk := S.refFlight.launch_bounds_at_turn (C:=D.cut) (L:=low) (V:=U) epsPos unit fz (p:=1) zero_lt_one
    ((D.beyond.trans (D.interval.trans D.separated)).trans_le later) stop
    (lowQ.trans_eq (radialChart_eval P m j b σ R⁻¹ 1 w))
    (fun x hx => (le_abs_self _).trans (show |F.eval (σ*x)|≤U from by simpa only [F,radialChart_eval] using Umax (R⁻¹,w) ⟨ri,hw⟩ x hx))
  have hit : S.reference≤top := hk.2.trans (by dsimp only [top]; linarith only [mul_le_mul_of_nonneg_right sqrtSmall cc.le])
  have firstB : ∀ x∈Icc (1/2) D.cut, |Q.derivative.eval x|≤A := first (R⁻¹,w) ⟨ri,hw⟩
  have secondB : ∀ x∈Icc (1/2) D.cut, |Q.derivative.derivative.eval x|≤V := second (R⁻¹,w) ⟨ri,hw⟩
  have fallsB : ∀ x∈Icc D.left D.cut, N≤ -Q.derivative.eval x := falls w hw
  have roomB : ε≤(D.buffer^2-D.right^2)/2 := room
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := radialChart_eval .. 
  have raw := @marked_ratio F Q ε σ H z z₀ D.left D.right D.buffer D.cut A V N low top δ S S₀ epsPos unit fz coord
    D.beyond hz hz₀ D.separated later stop roomB ap vp np firstB secondB fallsB lp lowQ hit dp axis
  apply raw.trans (le_trans _ (le_max_right 0 K))
  dsimp only [K]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right small (sq_nonneg δ)) (by positivity)

end ClassicalLienard.Cap
