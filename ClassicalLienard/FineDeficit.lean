module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.LevelSlope
public import ClassicalLienard.LevelSecant

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field turnRadius turnPotential chart radialChart lowerHit
set_option maxHeartbeats 650000

/-- Uniform fine comparison of ordinary launch deficits at two actual
turns. The ordinates h and k are measured in the original field. -/
theorem fine_deficit_rate {P : ℝ[X]} {m j : ℕ} (zero : P.eval 0=0) (degree : P.natDegree=m)
    (cp : 0<P.leadingCoeff) (even : Even m) (gm : 2 < m) (jm : j < m) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H v : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H)
    (hv : v∈Ioo D.left D.right) (vz : crest m P.leadingCoeff v=0)
    {A : ℝ} (ap : 0≤A) {η : ℝ} (ep : 0<η) :
    let κ := -(crestPolynomial m P.leadingCoeff).derivative.eval v/v
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := chart P m j b R⁻¹ w
      let ε := (R/R^m)^2
      ∀ h, |h|≤A → ∀ k, |k|≤A → ∀ z∈Icc D.left D.right, ∀ z₀∈Icc D.left D.right,
      ∀ (S : DescendingMark F ε σ H z) (S₀ : DescendingMark F ε σ H z₀),
        S.flight.path S.time 1=h/R^m → S₀.flight.path S₀.time 1=k/R^m →
        D.buffer≤turnRadius F ε σ S.reference → turnRadius F ε σ S.reference≤D.cut →
        |(ε*R^m)*Real.log ((S.reference-S.upper)/(S₀.reference-S₀.upper))-κ*(h-k)|<η := by
  intro κ
  obtain ⟨K,kp,ratio⟩ := uniform_marked_ratio zero degree cp even gm jm b M σ side D
  let tol := (η/2)/(2*A+1)
  have bigA : 0<2*A+1 := by linarith
  have tp : 0<tol := div_pos (half_pos ep) bigA
  have small : Tendsto (fun R : ℝ => K/R^(m-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [ratio,regular_chart_crest degree (by omega) jm even cp b M σ side D,
    slope_at_small_level degree (by omega) jm even cp b M A σ side D hv vz tp,
    small.eventually_lt_const (half_pos ep),eventually_gt_atTop (0:ℝ)] with R ratios crests slopes tiny rp
  intro w hw F ε h hh k hk z hz z₀ hz₀ S S₀ lev lev₀ later stop
  let Q := radialChart P m j b σ R⁻¹ w
  let logGap := Real.log ((S.reference-S.upper)/(S₀.reference-S₀.upper))
  have powp := pow_pos rp m
  have pos : 0<ε := sq_pos_of_pos (div_pos rp powp)
  have spr : 0<ε*R^m := mul_pos pos powp
  have act := radial_level_secant (crests w hw).some (zero_lt_one.trans D.beyond)
    (D.separated.trans D.finite).le hz₀ hz
  obtain ⟨x,between,ord,xact⟩ := act
  have qz : Q.eval z=h/R^m := (radialChart_eval P m j b σ R⁻¹ z w).trans (S.turning.symm.trans lev)
  have qz₀ : Q.eval z₀=k/R^m := (radialChart_eval P m j b σ R⁻¹ z₀ w).trans (S₀.turning.symm.trans lev₀)
  change Q.eval x∈uIcc (Q.eval z₀) (Q.eval z) at ord
  rw [qz,qz₀] at ord
  have bound (a : ℝ) (ha : |a|≤A) : a/R^m∈Icc (-(A/R^m)) (A/R^m) := by
    apply abs_le.mp; rw [abs_div,abs_of_pos powp]; exact div_le_div_of_nonneg_right ha powp.le
  have reg := slopes w hw x (uIcc_subset_Icc hz₀ hz between) (abs_le.mpr (uIcc_subset_Icc (bound k hk) (bound h hh) ord))
  let ν := -Q.derivative.eval x/x
  change |ν-κ|<tol at reg
  have raw := ratios w hw z hz z₀ hz₀ S S₀ later stop
  change (∫ u in z₀^2/2..z^2/2, potentialFall Q u^2)= -(Q.eval z-Q.eval z₀)*ν at xact
  change |logGap+(∫ u in z₀^2/2..z^2/2, potentialFall Q u^2)/ε|≤K at raw
  rw [xact,qz,qz₀] at raw
  have part : |(ε*R^m)*logGap-(h-k)*ν|≤(ε*R^m)*K := by
    have eq : (ε*R^m)*(logGap+(-(h/R^m-k/R^m)*ν)/ε)=(ε*R^m)*logGap-(h-k)*ν := by field_simp; ring
    rw [← eq,abs_mul,abs_of_pos spr]
    exact mul_le_mul_of_nonneg_left raw spr.le
  have scale : (ε*R^m)*K=K/R^(m-2) := by
    dsimp only [ε]
    have pow : R^m=R^(m-2)*R^2 := by rw [← pow_add]; congr 1; omega
    rw [pow]; field_simp
  have dh : |h-k|≤2*A := (abs_sub _ _).trans (by linarith only [hh,hk])
  have other : |(h-k)*(ν-κ)|≤η/2 := by
    rw [abs_mul]
    have prod := mul_le_mul dh reg.le (abs_nonneg _) (by linarith only [ap] : 0≤2*A)
    apply prod.trans
    have one := mul_le_mul_of_nonneg_right (by linarith : 2*A≤2*A+1) tp.le
    dsimp only [tol] at one
    rwa [mul_div_cancel₀ _ bigA.ne'] at one
  change |(ε*R^m)*logGap-κ*(h-k)|<η
  rw [show (ε*R^m)*logGap-κ*(h-k)=((ε*R^m)*logGap-(h-k)*ν)+(h-k)*(ν-κ) by ring]
  exact (abs_add_le ..).trans_lt (lt_of_le_of_lt (add_le_add part other) (by rw [scale]; linarith only [tiny]))

end ClassicalLienard.Cap

