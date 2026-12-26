module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldAction
public import SparseLienard.ReferenceTurnAction

public section

/-! First variation of the total divergence on the physical reference
flight at a fixed exterior lower depth. Both halves use the same scaled
depth and the estimates hold throughout the compact control box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential normalized foldEpsilon crest radial actionCoefficient slopeIntegral sideAction turnRadius
set_option maxHeartbeats 3200000

theorem reference_action_rate {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M σ : ℝ) (side : σ=1 ∨ σ= -1) {H z₀ η : ℝ} (hp : 0<H)
    (past : 1<z₀) (level : crest d P.leadingCoeff z₀= -H) (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ∀ {h : ℝ} (S : HalfFlight (field F ε) σ h (-H)),
        |(-ε*sideAction S-slopeIntegral g g 1 z₀)*R-σ*actionCoefficient P d w z₀|<η := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  have dc := (((zero_lt_one.trans D.beyond).trans D.interval).trans D.separated).trans D.finite
  have lc := (D.interval.trans D.separated).trans D.finite
  have anti := crest_falls (by omega : 1≤d) cp
  have loc : z₀∈Icc D.left D.cut := by
    constructor
    · by_contra! bad
      have cmp := anti (show z₀∈Ici 1 from past.le) (show D.left∈Ici 1 from D.beyond.le) bad
      linarith only [cmp,D.left_pos,level,hp]
    · by_contra! bad
      have cmp := anti (show D.cut∈Ici 1 from D.beyond.le.trans lc.le) (show z₀∈Ici 1 from past.le) bad
      linarith only [cmp,D.barrier,level]
  obtain ⟨L,bnd⟩ := (smooth_radial P d m σ).derivPoly.divXPoly.compact_variation
    (isCompact_Icc.prod (compact_controlBox lo hi M) : IsCompact (Icc (-(1:ℝ)) 1 ×ˢ controlBox lo hi M)) dc.le
  have power (K : ℝ) : Tendsto (fun R : ℝ => K/R^(d-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have slow : ∀ᶠ R : ℝ in atTop, Real.sqrt (foldEpsilon d R)*D.cut*R=D.cut/R^(d-2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    rw [sqrt_foldEpsilon (by omega) rp,show R^(d-1)=R^(d-2)*R by rw [← pow_succ]; congr 1; omega]
    field_simp
  have ht := half_pos tol
  filter_upwards [uniform_descending_marks_at dvd deg ed mm md lo hi M 0 hp D,
    normalized_uniform deg md ed lo hi M D.cut (show 0<H/4 by linarith),
    tendsto_inv_atTop_zero.eventually (regular_radial_crest (m := m) (by omega : 1≤d) cp lo hi M σ D),
    uniform_radial_level_action deg cp ed mm md lo hi M σ side D.beyond lc.le loc level (power D.cut) ht,
    (power D.cut).eventually_lt_const (show 0<H/4 by linarith),
    (power (2*D.cut*L)).eventually_lt_const ht,slow,eventually_gt_atTop (1:ℝ)] with R marks close reg action small err scale big
  have rp := zero_lt_one.trans big
  have ep : 0<foldEpsilon d R := by unfold foldEpsilon; positivity
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  intro w hw
  dsimp only
  intro h S
  let F := normalized P d m R w
  let ε := foldEpsilon d R
  let Q := radial P d m σ R⁻¹ w
  let G := (reg w hw).some
  obtain ⟨_,_,J,_,early,stop,_⟩ := marks w hw σ side 0 (by simp)
  obtain ⟨flip,_,_⟩ := S.exists_flip
  have eq : h=J.reference := by
    have f := lowerHit_eq flip
    rw [J.reference_eq]; simp only [neg_neg] at f; linarith only [f]
  let z := turnRadius F ε σ h
  have ze : z=turnRadius F ε σ J.reference := congrArg (turnRadius F ε σ) eq
  have before : D.left≤z := (D.interval.trans D.separated).le.trans (early.le.trans_eq ze.symm)
  have cut : z≤D.cut := ze.trans_le stop
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := by simp only [Q,F,radial_eq deg md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have pz := ((double_zero_iff _).mp (normalized_double_zero dvd (by omega : 2≤d) mm R w)).1
  have sl := radial_slope dvd deg md mm ed rp w σ side
  have factor := radial_slope_factor dvd deg md mm ed rp w σ side
  have ti : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big.le⟩
  have rate := S.reference_turn_action ep unit pz G coord sl factor before cut (fun x hx => by
    have low := (abs_lt.mp (close w hw σ side x ⟨hx.1,hx.2.trans lc.le⟩)).1
    have cap := D.cap x ⟨hx.1,hx.2.trans (D.interval.trans D.separated).le⟩
    have nn : 0≤Real.sqrt ε*D.cut := mul_nonneg (Real.sqrt_nonneg _) dc.le
    have sc := (le_mul_of_one_le_right nn big.le).trans_eq scale
    rw [coord]; linarith only [low,cap,sc,small]) (fun x hx => (bnd (R⁻¹,w) ⟨ti,hw⟩ x hx).2)
  have vary := action w hw G z ⟨before,cut⟩ (by
    rw [sub_neg_eq_add,abs_mul,abs_of_pos rp]
    exact (mul_le_mul_of_nonneg_right rate.1 rp.le).trans_eq scale)
  have ec : 2*Real.sqrt ε*D.cut*L*R<η/2 := by
    calc
      _ = 2*L*(Real.sqrt ε*D.cut*R) := by ring
      _ = (2*D.cut*L)/R^(d-2) := by rw [scale]; ring
      _ < _ := err
  have loss := (mul_le_mul_of_nonneg_right rate.2 rp.le).trans_lt ec
  have am (u : ℝ) : |u| * R=|u*R| := by rw [abs_mul,abs_of_pos rp]
  rw [am] at loss
  have h₁ := abs_lt.mp loss
  have h₂ := abs_lt.mp vary
  apply abs_lt.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end SparseLienard.R48Fold
