module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldDescent
public import SparseLienard.UniformPeak

@[expose] public section

/-! The second matching residual measured at the common prescribed lower
intercept. The two reference ordinates belong to the same polynomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 800000
attribute [local irreducible] field turnPotential lowerHit

def upperReference (P : ℝ[X]) (ε σ H : ℝ) := -lowerHit (field (-P) ε) σ H

theorem DescendingMark.reference_envelope {P : ℝ[X]} {ε σ H z C : ℝ}
    (S : DescendingMark P ε σ H z) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (past : 1<turnRadius P ε σ S.reference) (cut : turnRadius P ε σ S.reference≤C) :
    P.eval (σ*1)≤upperReference P ε σ H ∧
      ∃ x∈Icc 0 C, upperReference P ε σ H≤P.eval (σ*x)+Real.sqrt ε*C := by
  have ref : S.reference=upperReference P ε σ H := S.reference_eq
  rw [← ref]
  let F := S.refFlight
  obtain ⟨q,hq,tr,_⟩ := F.unique_turn zero ep
  have r := F.turnRadius_eq ep unit zero hq (sub_eq_zero.mp tr)
  rw [r] at past cut
  have reached := passed_value_le_upper_hit F ep.le unit zero_lt_one ⟨q,⟨hq.1.le,hq.2.le⟩,past⟩
  obtain ⟨x,hx,_,_,loss⟩ := F.prefix_max_at_launch ep unit zero hq (sub_eq_zero.mp tr)
  exact ⟨reached,x,⟨hx.1,hx.2.trans cut⟩,by linarith only [loss,mul_le_mul_of_nonneg_left cut (Real.sqrt_nonneg ε)]⟩

namespace R48Fold
def referenceResidual (P : ℝ[X]) (ε R H : ℝ) :=
  (upperReference P ε 1 H-upperReference P ε (-1) H)*R/2

private theorem signed_crest_jet {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    (ed : Even d) (w : Controls) (σ : ℝ) (side : σ=1 ∨ σ= -1) :
    firstJet P d m 0 w (σ*1)=σ*(P.coeff (d-1)+w.2.1+w.2.2) := by
  rw [firstJet_zero degree md]
  have odd₁ := Nat.Even.sub_odd (by omega : 1≤d) ed (by decide : Odd 1)
  have odd₂ := ed.add_odd (by decide : Odd 1)
  have odd₃ := ed.add_odd (by decide : Odd 3)
  rcases side with rfl|rfl
  · simp
  · simp [odd₁.neg_one_pow,odd₂.neg_one_pow,odd₃.neg_one_pow]; ring

private theorem reference_side_jet {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M σ : ℝ) (side : σ=1 ∨ σ= -1) {H η : ℝ} (hp : 0<H) (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      |(upperReference (normalized P d m R w) (foldEpsilon d R) σ H-crest d P.leadingCoeff 1)*R-
        σ*(P.coeff (d-1)+w.2.1+w.2.2)|<η := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  let J := fun z : ℝ × Controls × ℝ => firstJet P d m z.1 z.2.1 (σ*z.2.2)
  have into : Continuous (fun z : ℝ × Controls × ℝ => (z.1,z.2.1,σ*z.2.2)) := by fun_prop
  have jc : Continuous J := (continuous_firstJet P d m).comp into
  have upper := compact_peak_upper_jet (compact_controlBox lo hi M) (J := Icc 0 D.cut) isCompact_Icc
    (E := crest d P.leadingCoeff) (by unfold crest; fun_prop)
    (fun x hx ne => crest_strict_max (by omega) cp hx.1 ne) J jc (half_pos ep)
  have lower := compact_peak_lower_jet (compact_controlBox lo hi M) J jc 1 (half_pos ep)
  have slow : Tendsto (fun R : ℝ => D.cut/R^(d-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [tendsto_inv_atTop_zero.eventually upper,tendsto_inv_atTop_zero.eventually lower,
    uniform_descending_marks_at dvd degree ed mm md lo hi M 0 hp D,slow.eventually_lt_const (half_pos ep),
    eventually_gt_atTop (0:ℝ)] with R top bottom shots loss rp
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have powd : R^(d-1)=R^(d-2)*R := by rw [← pow_succ]; congr 1; omega
  have speed : Real.sqrt (foldEpsilon d R)*D.cut*R<η/2 := by
    rw [sqrt_foldEpsilon (by omega) rp,powd]
    convert loss using 1
    field_simp
  intro w hw
  obtain ⟨z,_,S,_,far,cut,_⟩ := shots w hw σ side 0 (by simp)
  obtain ⟨low,x,hx,high⟩ := S.reference_envelope (sq_pos_of_pos (div_pos rp (pow_pos rp d))) unit
    ((double_zero_iff _).mp (normalized_double_zero dvd (by omega) mm ..)).1
    (((D.beyond.trans D.interval).trans D.separated).trans far) cut
  have evalAt (y : ℝ) := (normalized_eval degree md rp w (σ*y)).trans
    (congrArg (·+R⁻¹*J (R⁻¹,w,y)) (crest_side ed P.leadingCoeff σ y side))
  rw [evalAt] at low high
  have up := top w hw x hx (inv_pos.mpr rp)
  have down := mul_lt_mul_of_pos_left (bottom w hw) (inv_pos.mpr rp)
  have signed : J (0,w,1)=σ*(P.coeff (d-1)+w.2.1+w.2.2) := signed_crest_jet degree md ed w σ side
  rw [← signed]
  apply abs_lt.mpr
  constructor
  · have h := mul_lt_mul_of_pos_right (lt_of_lt_of_le (add_lt_add_right down _) low) rp
    field_simp at h
    linarith
  · have h := mul_lt_mul_of_pos_right (lt_of_le_of_lt high (add_lt_add_left up _)) rp
    field_simp at h
    linarith

/-- The measured M2 residual divided by the inverse-scale factor
converges uniformly to its affine coefficient functional. The paper's
normalization by 2α additionally divides both sides by b₁. -/
theorem uniform_reference_residual {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M : ℝ) {H η : ℝ} (hp : 0<H) (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      |referenceResidual (normalized P d m R w) (foldEpsilon d R) R H-
        (P.coeff (d-1)+w.2.1+w.2.2)|<η := by
  filter_upwards [reference_side_jet dvd degree cp ed mm md lo hi M 1 (.inl rfl) hp ep,
    reference_side_jet dvd degree cp ed mm md lo hi M (-1) (.inr rfl) hp ep] with R plus minus
  intro w hw
  obtain ⟨a,b⟩ := abs_lt.mp (plus w hw)
  obtain ⟨c,e⟩ := abs_lt.mp (minus w hw)
  simp only [one_mul,neg_one_mul] at a b c e
  unfold referenceResidual
  apply abs_lt.mpr; constructor <;> linarith only [a,b,c,e]

end R48Fold
end SparseLienard
