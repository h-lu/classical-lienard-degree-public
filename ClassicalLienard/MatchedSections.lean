module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FineDeficit
public import ClassicalLienard.CanonicalHits
public import ClassicalLienard.Matching

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential chart radialChart levelLaunch
set_option maxHeartbeats 800000

/-- Uniform one-side rate for canonical, physical-height selections, including
any bounded control path, without a calibration hypothesis. -/
theorem selected_log_limit {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M σ : ℝ) (side : σ=1 ∨ σ= -1) {H v : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    (hv : v∈Ioo D.left D.right) (vz : crest m P.leadingCoeff v=0)
    {w : ℝ → ℝ×ℝ} (boxed : ∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M) (h k : ℝ) :
    let g := fun R y => R^m*(referenceHeight P m j b R H σ (w R)-levelLaunch P m j b σ R D.left D.right (w R) y)
    let κ := -(crestPolynomial m P.leadingCoeff).derivative.eval v/v
    Tendsto (fun R => ((R/R^m)^2*R^m)*Real.log (g R h/g R k)) atTop (𝓝 (κ*(h-k))) := by
  intro g κ
  let A := max |h| |k|
  have ap : 0≤A := (abs_nonneg h).trans (le_max_left ..)
  apply Metric.tendsto_nhds.mpr
  intro η ep
  filter_upwards [fine_deficit_rate zero degree cp even gm jm b M σ side D hv vz ap ep,
    level_selection degree (by omega) jm even cp zero focus b M A σ side hp D,boxed,eventually_gt_atTop (0:ℝ)] with R rate sels hw rp
  have marks := (sels.2 (w R) hw).2.2
  obtain ⟨z,hz,S,lev,up,ref,past,stop⟩ := marks h (le_max_left ..)
  obtain ⟨x,hx,T,val,upper,reference,_,_⟩ := marks k (le_max_right ..)
  have result := rate (w R) hw h (le_max_left ..) k (le_max_right ..) z (Ioo_subset_Icc_self hz) x (Ioo_subset_Icc_self hx) S T lev val past.le stop
  rw [Real.dist_eq]
  dsimp only [g]
  rw [mul_div_mul_left _ _ (pow_pos rp m).ne',← up,← upper]
  simpa only [ref,reference] using result

/-- The only calibration assumptions in the physical entrance transfer are
two equalities of canonical, actual launch heights in the very same field. -/
theorem matched_sections {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M Δ : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    {w : ℝ → ℝ×ℝ} (boxed : ∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M)
    (refs : ∀ᶠ R in atTop, referenceHeight P m j b R H 1 (w R)=referenceHeight P m j b R H (-1) (w R))
    (calibrated : ∀ᶠ R in atTop, levelLaunch P m j b 1 R D.left D.right (w R) Δ=levelLaunch P m j b (-1) R D.left D.right (w R) 0) :
    ∃ κ : ℝ, ∃ G : MatchedGaps Δ κ,
      G.plus=(fun R y => R^m*levelLaunch P m j b 1 R D.left D.right (w R) y) ∧
      G.minus=(fun R y => R^m*levelLaunch P m j b (-1) R D.left D.right (w R) y) ∧
      G.refHeight=(fun R => R^m*referenceHeight P m j b R H 1 (w R)) := by
  obtain ⟨v,hv,vz⟩ := zero_on_descent D
  let κ := -(crestPolynomial m P.leadingCoeff).derivative.eval v/v
  let h := fun σ R y => R^m*levelLaunch P m j b σ R D.left D.right (w R) y
  let H₀ := fun R => R^m*referenceHeight P m j b R H 1 (w R)
  let μ := fun R : ℝ => (R/R^m)^2*R^m
  have oneRef {σ : ℝ} (side : σ=1 ∨ σ= -1) :
      ∀ᶠ R in atTop, referenceHeight P m j b R H σ (w R)=referenceHeight P m j b R H 1 (w R) := by
    rcases side with rfl|rfl
    · exact .of_forall (fun _ => rfl)
    · exact refs.mono (fun _ e => e.symm)
  have inside {σ : ℝ} (side : σ=1 ∨ σ= -1) (y : ℝ) : ∀ᶠ R in atTop, h σ R y<H₀ R := by
    filter_upwards [level_selection degree (by omega) jm even cp zero focus b M |y| σ side hp D,
      boxed,oneRef side,eventually_gt_atTop (0:ℝ)] with R all hw same rp
    obtain ⟨_,_,S,_,up,ref,_,_⟩ := (all.2 (w R) hw).2.2 y le_rfl
    exact mul_lt_mul_of_pos_left ((up.symm.trans_lt S.upper_lt).trans_eq (ref.trans same)) (pow_pos rp m)
  have regular {σ : ℝ} (side : σ=1 ∨ σ= -1) (l r : ℝ) : ∀ᶠ R in atTop,
      ContinuousOn (h σ R) (Icc l r) ∧ StrictAntiOn (h σ R) (Icc l r) := by
    let A := max |l| |r|
    have sub : Icc l r⊆Icc (-A) A := Icc_subset_Icc (by linarith only [neg_abs_le l,le_max_left |l| |r|]) ((le_abs_self r).trans (le_max_right ..))
    filter_upwards [level_selection degree (by omega) jm even cp zero focus b M A σ side hp D,boxed,
      eventually_gt_atTop (0:ℝ)] with R all hw rp
    obtain ⟨cc,order,_⟩ := all.2 (w R) hw
    exact ⟨continuousOn_const.mul (cc.mono sub),fun _ hx _ hy lt => mul_lt_mul_of_pos_left (order (sub hx) (sub hy) lt) (pow_pos rp m)⟩
  have rate {σ : ℝ} (side : σ=1 ∨ σ= -1) (y k : ℝ) : Tendsto (fun R => μ R*Real.log ((H₀ R-h σ R y)/(H₀ R-h σ R k))) atTop (𝓝 (κ*(y-k))) := by
    have raw := selected_log_limit degree gm jm even cp zero focus b M σ side hp D hv vz boxed y k
    apply raw.congr'
    filter_upwards [oneRef side] with R eq
    simp only [h,H₀,μ,eq,mul_sub]
  refine ⟨κ,⟨h 1,h (-1),H₀,μ,?_,fall_at_zero (by omega) cp (D.beyond.trans hv.1),?_,inside (.inl rfl),
    inside (.inr rfl),regular (.inr rfl),fun l r => (regular (.inl rfl) l r).mono (fun _ e => e.2),fun y => rate (.inl rfl) y Δ,?_⟩,rfl,rfl,rfl⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    dsimp only [μ]; positivity
  · exact calibrated.mono (fun R eq => congrArg (fun a : ℝ => R^m*a) eq)
  · intro y; simpa only [sub_zero] using rate (.inr rfl) y 0

/-- All shifted entrance signs transfer to the same physical polynomial at
strictly ordered upper launches whenever both exterior controls are matched. -/
theorem matched_entrance_tests {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M Δ : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    {w : ℝ → ℝ×ℝ} (boxed : ∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M)
    (refs : ∀ᶠ R in atTop, referenceHeight P m j b R H 1 (w R)=referenceHeight P m j b R H (-1) (w R))
    (calibrated : ∀ᶠ R in atTop, levelLaunch P m j b 1 R D.left D.right (w R) Δ=levelLaunch P m j b (-1) R D.left D.right (w R) 0)
    {k : ℕ} (y : Fin k → ℝ) (order : StrictAnti y)
    (different : ∀ i, incomingHit P 1 (-1) (y i-Δ)≠incomingHit P 1 1 (y i)) :
    let W := fun R => exterior P m j P.leadingCoeff b R (w R).1 (w R).2
    let h := fun R z => R^m*levelLaunch P m j b 1 R D.left D.right (w R) z
    ∀ᶠ R in atTop, StrictMono (fun i => h R (y i)) ∧ ∀ i,
      0<(incomingHit P 1 (-1) (y i-Δ)-incomingHit P 1 1 (y i))*displacement (W R) (h R (y i)) := by
  intro W h
  obtain ⟨κ,G,plus,minus,_⟩ := matched_sections degree gm jm even cp zero focus b M Δ hp D boxed refs calibrated
  let right := fun i => -incomingHit P 1 1 (y i)
  let left := fun i => -incomingHit P 1 (-1) (y i-Δ)
  have plusHit (i : Fin k) := (canonical_hit_limit degree gm jm even cp zero focus b M 1 (.inl rfl) hp D
    tendsto_id boxed (tendsto_const_nhds (x:=y i))).neg
  have minusHit (i : Fin k) := (canonical_hit_limit degree gm jm even cp zero focus b M (-1) (.inr rfl) hp D
    (w:=fun p : ℝ×ℝ => w p.1) (R:=Prod.fst) (y:=Prod.snd)
    (tendsto_fst (g:=𝓝 (y i-Δ))) (tendsto_fst.eventually boxed) tendsto_snd).neg
  have result := G.transfer_finite W y right left order (fun i e => different i (neg_inj.mp e).symm)
    (fun i => by rw [plus]; exact plusHit i) (fun i => by rw [minus]; exact minusHit i)
  simpa only [plus,h,right,left,neg_sub_neg] using result

end ClassicalLienard.Cap

