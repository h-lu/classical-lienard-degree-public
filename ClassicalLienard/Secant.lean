module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FocusReturn
public import SparseLienard.ScalarIntervalBounds

public section

noncomputable section
namespace ClassicalLienard
open Polynomial Set SparseLienard

@[expose] public section -- compatibility: public reduction
def ordinateRadius {q : ℝ → ℝ} {ε h b : ℝ} (G : PotentialGraph q ε h b) (y : ℝ) := G.radius (h-y)

def ordinatePotential {q : ℝ → ℝ} {ε h b : ℝ} (G : PotentialGraph q ε h b) (y : ℝ) := (ordinateRadius G y)^2/2
end -- compatibility: public reduction

private theorem potential_deriv {q : ℝ → ℝ} {ε h b y : ℝ} (G : PotentialGraph q ε h b) (hy : y ∈ Ioo b h) :
    HasDerivAt (ordinatePotential G) ((q (ordinateRadius G y)-y)/ε) y := by
  have hy' : h-y ∈ Ioo 0 (h-b) := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  convert! (G.equation _ hy').comp y ((hasDerivAt_id y).const_sub h) using 1
  simp only [ordinateRadius]; ring

private def powerChord : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => x^n+y*powerChord n x y

private theorem chord_power (n : ℕ) (x y : ℝ) : x^n-y^n=(x-y)*powerChord n x y := by
  induction n with
  | zero => simp [powerChord]
  | succ n ih =>
    calc
      _ = (x-y)*x^n+y*(x^n-y^n) := by rw [pow_succ,pow_succ]; ring
      _ = _ := by rw [ih]; dsimp [powerChord]; ring

private theorem chord_continuous (n : ℕ) : Continuous (fun p : ℝ×ℝ => powerChord n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_fst.pow n).add (continuous_snd.mul ih)

def polynomialChord (P : ℝ[X]) (x y : ℝ) := ∑ i ∈ P.support, P.coeff i*powerChord i x y

theorem polynomial_chord_continuous (P : ℝ[X]) : Continuous (fun p : ℝ×ℝ => polynomialChord P p.1 p.2) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (chord_continuous i))

theorem polynomial_chord_eq (P : ℝ[X]) (x y : ℝ) :
    P.eval x-P.eval y=(x-y)*polynomialChord P x y := by
  simp only [eval_eq_sum,Polynomial.sum,← Finset.sum_sub_distrib,polynomialChord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change P.coeff i*x^i-P.coeff i*y^i=_
  rw [← mul_sub,chord_power]
  ring

private theorem linear_transport {d k : ℝ → ℝ} {l r : ℝ} (lr : l≤r)
    (dc : ContinuousOn d (Icc l r)) (kc : ContinuousOn k (Icc l r))
    (de : ∀ y ∈ Ioo l r, HasDerivAt d (k y*d y) y) :
    d r=Real.exp (∫ y in l..r,k y)*d l := by
  rcases lr.eq_or_lt with rfl|lt
  · simp
  obtain ⟨J,jc,jet⟩ := interval_primitive lt.le kc
  let Z := fun y => d y * Real.exp (-J y)
  have zero (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt Z 0 y := by
    convert! (de y hy).mul (jet y ⟨hy.1.le,hy.2.le⟩).neg.exp using 1
    ring
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope Z (fun _ => 0) lt (dc.mul (Real.continuous_exp.comp jc.neg).continuousOn) zero
  have constant := sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_pos.mpr lt).ne')
  change d r * Real.exp (-J r) = d l * Real.exp (-J l) at constant
  rw [Real.exp_neg,Real.exp_neg] at constant
  have area := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lt.le jc.continuousOn
    (fun y hy => jet y ⟨hy.1.le,hy.2.le⟩) (kc.intervalIntegrable_of_Icc lt.le)
  rw [area,Real.exp_sub]
  field_simp at constant ⊢
  linarith only [constant]

/-- On a common ordinate band one upper launch stays strictly outside the
other. The exact scaled log-ratio uses the same two physical arcs even if
the radial profile has folds or a nonzero linear term. -/
theorem upper_band_secant {P : ℝ[X]} {ε σ h₀ h₁ b₀ b₁ a : ℝ} (ep : 0<ε)
    (G : PotentialGraph (fun r => P.eval (σ*r)) ε h₀ b₀)
    (H : PotentialGraph (fun r => P.eval (σ*r)) ε h₁ b₁)
    (launch : h₀<h₁) (low₀ : b₀<a) (low₁ : b₁<a) (room : a≤h₀) :
    let d := fun y => ordinatePotential H y-ordinatePotential G y
    let sec := fun y => (P.eval (σ*ordinateRadius H y)-P.eval (σ*ordinateRadius G y))/d y
    (∀ y ∈ Icc a h₀, 0<d y) ∧ ε*(Real.log (d h₀)-Real.log (d a)) = ∫ y in a..h₀,sec y := by
  intro d sec
  let r := ordinateRadius H
  let s := ordinateRadius G
  let K := fun y => 2*σ*polynomialChord P (σ*r y) (σ*s y)/(r y+s y)
  have sh (y : ℝ) (hy : y ∈ Icc a h₀) : h₀-y ∈ Icc 0 (h₀-b₀) := ⟨by linarith only [hy.2],by linarith only [low₀,hy.1]⟩
  have rh (y : ℝ) (hy : y ∈ Icc a h₀) : h₁-y ∈ Ioo 0 (h₁-b₁) := ⟨by linarith only [hy.2,launch],by linarith only [low₁,hy.1]⟩
  have sc : ContinuousOn s (Icc a h₀) := G.continuous.comp (continuousOn_const.sub continuousOn_id) sh
  have rc : ContinuousOn r (Icc a h₀) := H.continuous.comp (continuousOn_const.sub continuousOn_id)
    (fun y hy => ⟨(rh y hy).1.le,(rh y hy).2.le⟩)
  have sumpos (y : ℝ) (hy : y ∈ Icc a h₀) : 0<r y+s y :=
    add_pos_of_pos_of_nonneg (H.positive _ (rh y hy)) (G.radius_nonneg (sh y hy))
  have dc : ContinuousOn d (Icc a h₀) := ((rc.pow 2).div_const 2).sub ((sc.pow 2).div_const 2)
  have kc : ContinuousOn K (Icc a h₀) :=
    (continuousOn_const.mul ((polynomial_chord_continuous P).comp_continuousOn
      ((continuousOn_const.mul rc).prodMk (continuousOn_const.mul sc)))).div (rc.add sc) (fun y hy => (sumpos y hy).ne')
  have chord (y : ℝ) (hy : y ∈ Icc a h₀) : K y*d y=P.eval (σ*r y)-P.eval (σ*s y) := by
    rw [polynomial_chord_eq]
    change (2*σ*polynomialChord P _ _/(r y+s y))*(r y^2/2-s y^2/2)=_
    field_simp [(sumpos y hy).ne']; ring
  have deriv (y : ℝ) (hy : y ∈ Ioo a h₀) : HasDerivAt d ((K y/ε)*d y) y := by
    have hi : y∈Icc a h₀ := ⟨hy.1.le,hy.2.le⟩
    convert! (potential_deriv H ⟨low₁.trans hy.1,hy.2.trans launch⟩).sub
      (potential_deriv G ⟨low₀.trans hy.1,hy.2⟩) using 1
    change K y/ε*d y=(P.eval (σ*r y)-y)/ε-(P.eval (σ*s y)-y)/ε
    rw [div_mul_eq_mul_div, chord y hi]
    ring
  have upper : 0<d h₀ := by
    change 0<r h₀^2/2-(G.radius (h₀-h₀))^2/2
    have rp := H.positive _ (rh _ (right_mem_Icc.mpr room))
    change 0<r h₀ at rp
    simp only [sub_self,G.start,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero]
    positivity
  have transport (y : ℝ) (hy : y ∈ Icc a h₀) :
      d h₀=Real.exp (∫ t in y..h₀, K t/ε)*d y :=
    linear_transport hy.2 (dc.mono (Icc_subset_Icc_left hy.1)) ((kc.div_const ε).mono (Icc_subset_Icc_left hy.1))
      (fun t ht => deriv t ⟨hy.1.trans_lt ht.1,ht.2⟩)
  have positive (y : ℝ) (hy : y ∈ Icc a h₀) : 0<d y :=
    pos_of_mul_pos_right ((transport y hy) ▸ upper) (Real.exp_pos _).le
  refine ⟨positive,?_⟩
  have atA := left_mem_Icc.mpr room
  have identity : (∫ y in a..h₀,sec y) = ∫ y in a..h₀,K y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le room] at hy
    exact (div_eq_iff (positive y hy).ne').mpr (chord y hy).symm
  have ratio := congrArg Real.log (transport a atA)
  rw [Real.log_mul (Real.exp_ne_zero _) (positive a atA).ne',Real.log_exp,intervalIntegral.integral_div] at ratio
  rw [identity,ratio]
  field_simp
  ring

/-- The ordinate graphs above agree, at every physical time, with the
signed abscissas of the two original polynomial half-flights. -/
theorem physical_upper_band {P : ℝ[X]} {ε σ h₀ h₁ b₀ b₁ a : ℝ} (ep : 0<ε) (unit : σ*σ=1)
    (F : HalfFlight (field P ε) σ h₀ b₀) (J : HalfFlight (field P ε) σ h₁ b₁)
    (launch : h₀<h₁) (low₀ : b₀<a) (low₁ : b₁<a) (room : a≤h₀) :
    ∃ (G : PotentialGraph (fun r => P.eval (σ*r)) ε h₀ b₀)
      (H : PotentialGraph (fun r => P.eval (σ*r)) ε h₁ b₁),
      (∀ t ∈ Icc 0 F.time, ordinateRadius G (F.path t 1)=σ*F.path t 0) ∧
      (∀ t ∈ Icc 0 J.time, ordinateRadius H (J.path t 1)=σ*J.path t 0) ∧
      let d := fun y => ordinatePotential H y-ordinatePotential G y
      (∀ y ∈ Icc a h₀, 0<d y) ∧ ε*(Real.log (d h₀)-Real.log (d a)) =
        ∫ y in a..h₀,(P.eval (σ*ordinateRadius H y)-P.eval (σ*ordinateRadius G y))/d y := by
  obtain ⟨G,g⟩ := F.potential ep unit
  obtain ⟨H,h⟩ := J.potential ep unit
  exact ⟨G,H,g,h,upper_band_secant ep G H launch low₀ low₁ room⟩

end ClassicalLienard

