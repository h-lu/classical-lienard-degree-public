module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldPairedAscent
public import SparseLienard.R48FoldEnclosingReference
public import SparseLienard.R48FoldResidual

@[expose] public section

/-! Calibration boxes preserving both physical action orders. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def AscendingActionOrder (P : ℝ[X]) (a l b ω : ℝ) : Prop :=
  ∀ A : AscendingMark P 1 a l b, 0<ω*(sideAction A.left-sideAction A.right)

theorem HalfFlight.turnRadius_rescale {P : ℝ[X]} {ε σ h b A B : ℝ} (F : HalfFlight (field P ε) σ h b)
    (ep : 0<ε) (zero : P.eval 0=0) (ap : 0<A) (bp : 0<B) :
    turnRadius (rescaled P A B) (ε*(B/A)^2) σ (B*h)=A*turnRadius P ε σ h := by
  unfold turnRadius
  rw [F.turnPotential_rescale ep zero ap bp,show 2*(A^2*turnPotential P ε σ h)=A^2*(2*turnPotential P ε σ h) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ap.le]

namespace R48Fold
attribute [local irreducible] field lowerHit turnRadius normalized foldEpsilon sideAction
set_option maxHeartbeats 850000

private theorem paired_ascent_unscale {P : ℝ[X]} {d m : ℕ} {R a l ω : ℝ} {w : Controls}
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (rp : 0<R)
    (cost : let F := normalized P d m R w
      let ε := foldEpsilon d R
      ∀ {h b c : ℝ} (S : HalfFlight (field F ε) 1 h b) (T : HalfFlight (field F ε) (-1) h c),
        turnRadius F ε 1 h=a → turnRadius F ε (-1) h≤1 → 0<ω*(sideAction T-sideAction S)) :
    AscendingActionOrder (literal P d m R w) (R*a) (R*l) (R*1) ω := by
  intro A
  let W := literal P d m R w
  have wp := ((double_zero_iff _).mp (literal_double_zero dvd hd mm R w)).1
  have vp := pow_pos rp d
  have eps : (1:ℝ)*((R^d)⁻¹/R⁻¹)^2=foldEpsilon d R := by
    rw [one_mul,foldEpsilon,div_eq_mul_inv,inv_inv,div_eq_mul_inv,mul_comm R]
  have turn := A.right.turnRadius_eq zero_lt_one (by norm_num) wp A.right_inside A.right_turn
  rw [one_mul,A.prescribed] at turn
  have below := A.left.turnRadius_eq zero_lt_one (by norm_num) wp A.left_inside A.left_turn
  simp only [neg_one_mul] at below
  have rpos := inv_pos.mpr rp
  have vpos := inv_pos.mpr vp
  have right := A.right.turnRadius_rescale zero_lt_one wp rpos vpos
  have left := A.left.turnRadius_rescale zero_lt_one wp rpos vpos
  rw [turn,inv_mul_cancel_left₀ rp.ne'] at right
  have cut : R⁻¹*turnRadius W 1 (-1) A.height≤1 := by
    calc
      _ ≤ R⁻¹*(R*1) := mul_le_mul_of_nonneg_left (below.trans_le A.partner.2) rpos.le
      _ = 1 := inv_mul_cancel_left₀ rp.ne' 1
  dsimp only at cost
  rw [normalized,← eps] at cost
  have order := cost (A.right.rescale rpos vpos) (A.left.rescale rpos vpos) right (left.trans_le cut)
  rwa [A.left.sideAction_rescale,A.right.sideAction_rescale] at order

theorem both_matched_action_boxes {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    {ω : ℝ} (side : ω=1 ∨ ω= -1) (orient : 0<ω*P.coeff (d-1)) :
    ∃ z>1, crest d P.leadingCoeff z=0 ∧ ∃ H>0, ∃ a∈Ioo (0:ℝ) 1, ∃ r>0, ∀ lo hi : ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ q∈Icc lo hi, ∀ u∈Ioo (-r) r, ∀ v∈Ioo (-r) r,
        let W := literal P d m R (calibratedControls P d z q u v)
        ReferenceActionOrder W 1 (R^d*H) ω ∧ AscendingActionOrder W (R*a) (R*(a/2)) (R*1) ω := by
  obtain ⟨z,zp,ze,H,hp,s,sp,ref⟩ := enclosing_reference_box dvd deg cp ed mm md side orient
  obtain ⟨a,ha,δ,dp,t,tp,rise⟩ := calibrated_rising_action (by omega : 4≤d) cp zp orient
  let r := min s t
  have incl {v : ℝ} (le : r≤v) : Ioo (-r) r ⊆ Ioo (-v) v := Ioo_subset_Ioo (neg_le_neg le) le
  refine ⟨z,zp,ze,H,hp,a,ha,r,lt_min sp tp,?_⟩
  intro lo hi
  obtain ⟨M,bounded⟩ := calibrated_bounded P d z lo hi r
  filter_upwards [ref lo hi,paired_ascent_action_rate dvd deg cp ed mm md lo hi M ha.1 ha.2 dp,eventually_gt_atTop (0:ℝ)]
    with R reference rate positive
  intro q hq u hu v hv
  let w := calibratedControls P d z q u v
  have bound := bounded q hq u ⟨hu.1.le,hu.2.le⟩ v ⟨hv.1.le,hv.2.le⟩
  have gap := rise q u v (incl (min_le_right ..) hu) (incl (min_le_right ..) hv)
  refine ⟨reference q hq u (incl (min_le_left ..) hu) v (incl (min_le_left ..) hv),?_⟩
  apply paired_ascent_unscale dvd (by omega : 2≤d) mm positive
  dsimp only
  intro h b c S T turn cut
  have est := abs_lt.mp (rate w bound S T turn cut)
  have strict : 0<ω*((foldEpsilon d R)*(sideAction T-sideAction S)*R) := by
    rcases side with rfl|rfl
    · linarith only [gap,est.2,dp]
    · linarith only [gap,est.1,dp]
  have eps : 0<foldEpsilon d R := by unfold foldEpsilon; positivity
  have prod : ω*(foldEpsilon d R*(sideAction T-sideAction S)*R)=(ω*(sideAction T-sideAction S))*(foldEpsilon d R*R) := by ring
  rw [prod] at strict
  exact pos_of_mul_pos_left strict (mul_pos eps positive).le

end R48Fold
end SparseLienard
