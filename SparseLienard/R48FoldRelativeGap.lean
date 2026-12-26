module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialDeficitRatio
public import SparseLienard.UniformPolynomialDescent
public import SparseLienard.R48FoldSelection
public import SparseLienard.R48FoldShape

public section

/-! The common-reference estimate on the literal terminal family, in its
normalized coordinates. One constant works for all controls and all pairs
of bounded physical heights on the specified side. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 700000

theorem crest_slope_negative {d : ℕ} (hd : 2≤d) {c x : ℝ} (cp : 0<c) (past : 1<x) :
    (crestPoly d c).derivative.divX.eval x<0 := by
  rw [crest_slope_poly hd]
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos cp dp) (pow_pos (zero_lt_one.trans past) _))
    (sub_neg.mpr (one_lt_pow₀ past (by decide)))

/-- The radii and deficits on both sides of this inequality are the unique
physical turns selected on the descent, for one field and one reference. -/
theorem uniform_relative_gap {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∃ C≥(0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ h : ℝ, |h|≤A → ∀ h₀ : ℝ, |h₀|≤A →
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let T := fun v => (levelRadius F σ D.left D.right (v/R^d))^2/2
      let Δ := fun v => selectedDeficit F ε σ H D.left D.right (v/R^d)
      let g := (radial P d m σ R⁻¹ w).derivative.divX
      0<Δ h ∧ 0<Δ h₀ ∧ |Real.log (Δ h/Δ h₀)+(∫ u in T h₀..T h, (radialFall g u)^2)/ε|≤C := by
  let K := controlBox lo hi M
  let box := Icc (-(1:ℝ)) 1 ×ˢ K
  have compact : IsCompact box := isCompact_Icc.prod (compact_controlBox ..)
  let sm := smooth_radial P d m σ
  let sf := sm.derivPoly.divXPoly
  obtain ⟨V,vp,Vb⟩ := sm.compact_eval_bound compact 0 D.cut
  obtain ⟨K₁,k₁p,b₁⟩ := sf.compact_eval_bound compact 0 D.cut
  obtain ⟨K₂,k₂p,b₂⟩ := sf.derivPoly.compact_eval_bound compact D.left D.cut
  have lc := (D.interval.trans D.separated).trans D.finite
  have dc := (zero_lt_one.trans D.beyond).trans lc
  obtain ⟨N,np,falls⟩ := sf.uniform_falling (E := (crestPoly d P.leadingCoeff).derivative.divX) (compact_controlBox lo hi M)
    (fun w => by simp only [radial_zero]) lc.le
    (fun x hx => crest_slope_negative (by omega) cp (D.beyond.trans_le hx.1))
  have hd : 1≤d := by omega
  have peak : 0<crest d P.leadingCoeff 1 := by
    have z : crest d P.leadingCoeff 0=0 := by simp [crest,zero_pow (by omega : d≠0)]
    rw [← z]
    exact crest_rises hd cp ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one
  let low := crest d P.leadingCoeff 1/2
  have lowp : 0<low := half_pos peak
  let C := ratioError K₁ N (K₂/D.left) ((D.right^2-D.left^2)/2) low (V+D.cut)
  have speed : Tendsto (fun R : ℝ => (1:ℝ)/R^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  refine ⟨max 0 C,le_max_left ..,?_⟩
  filter_upwards [uniform_descending_marks_at dvd degree ed mm md lo hi M A hp D,
    normalized_uniform degree md ed lo hi M D.cut lowp,tendsto_inv_atTop_zero.eventually falls,
    speed.eventually_lt_const zero_lt_one,(speed.pow 2).eventually_lt_const (by simpa using D.gap_pos),
    eventually_gt_atTop (1:ℝ)] with R marks close falling slow small big
  have rp := zero_lt_one.trans big
  have ep : 0<foldEpsilon d R := sq_pos_of_pos (div_pos rp (pow_pos rp _))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have ti : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big.le⟩
  intro w hw h hh h₀ hh₀
  let F := normalized P d m R w
  let g := (radial P d m σ R⁻¹ w).derivative.divX
  have coord (x : ℝ) : (radial P d m σ R⁻¹ w).eval x=F.eval (σ*x) := by
    simp only [F,radial_eq degree md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have slope := radial_slope dvd degree md mm ed rp w σ side
  have fall (x : ℝ) (hx : x∈Icc D.left D.cut) : N≤ -g.eval x := falling w hw x hx
  have desc : DescendsOn F σ D.left D.right := by
    intro x hx
    rw [← slope]
    have bound := fall x ⟨hx.1,hx.2.trans (D.separated.trans D.finite).le⟩
    exact mul_neg_of_pos_of_neg ((zero_lt_one.trans D.beyond).trans_le hx.1) (by linarith only [bound,np])
  obtain ⟨z,hz,S,hit,past,stop,_⟩ := marks w hw σ side h hh
  obtain ⟨z₀,hz₀,S₀,hit₀,_,_,_⟩ := marks w hw σ side h₀ hh₀
  have loc := levelRadius_eq desc hz (S.turning.symm.trans hit)
  have loc₀ := levelRadius_eq desc hz₀ (S₀.turning.symm.trans hit₀)
  have defEq := selectedDeficit_eq S unit desc hz hit
  have defEq₀ := selectedDeficit_eq S₀ unit desc hz₀ hit₀
  have atPeak := (abs_lt.mp (close w hw σ side 1 ⟨zero_le_one,(D.beyond.trans lc).le⟩)).1
  have lowhit : low≤F.eval (σ*1) := by dsimp only [F,low] at *; linarith only [atPeak]
  have high (x : ℝ) (hx : x∈Icc 0 D.cut) : F.eval (σ*x)≤V :=
    (coord x).symm.trans_le ((le_abs_self _).trans (Vb (R⁻¹,w) ⟨ti,hw⟩ x hx))
  have room : foldEpsilon d R≤D.gap := by rw [← Real.sq_sqrt ep.le,sqrt_foldEpsilon hd rp]; exact small.le
  have cap : V+Real.sqrt (foldEpsilon d R)*D.cut≤V+D.cut := by
    rw [sqrt_foldEpsilon hd rp]; linarith only [mul_le_mul_of_nonneg_right slow.le dc.le]
  have ratio := S.radial_log_deficit_ratio S₀ ep unit ((double_zero_iff _).mp (normalized_double_zero dvd (by omega) mm R w)).1
    slope zero_lt_one D.beyond (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz₀) D.separated.le past.le stop room
    k₁p np k₂p (b₁ (R⁻¹,w) ⟨ti,hw⟩) fall (b₂ (R⁻¹,w) ⟨ti,hw⟩) lowp lowhit high cap
  dsimp only
  rw [defEq,defEq₀,loc,loc₀]
  exact ⟨deficit_pos S,deficit_pos S₀,ratio.trans (le_max_right 0 C)⟩

end SparseLienard.R48Fold
