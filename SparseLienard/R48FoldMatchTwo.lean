module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldReference
public import SparseLienard.DescendingRescale

public section

/-! Exact matching of the two physical references with the other two
coefficients fixed. The result also gives the marks in the literal units. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 650000

theorem unscale_mark {P : ℝ[X]} {d m : ℕ} {R σ H z : ℝ} {w : Controls}
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (rp : 0<R) (unit : σ*σ=1)
    (S : DescendingMark (normalized P d m R w) (foldEpsilon d R) σ H z) :
    ∃ A : DescendingMark (literal P d m R w) 1 σ (R^d*H) (R*z),
      A.upper=R^d*S.upper ∧ A.reference=R^d*S.reference ∧ A.lower=R^d*S.lower ∧
      A.flight.path A.time 1=R^d*S.flight.path S.time 1 := by
  have pos := pow_pos rp d
  have un : rescaled (normalized P d m R w) R (R^d)=literal P d m R w := by
    apply Polynomial.funext; intro x
    simp only [normalized,eval_rescaled,div_inv_eq_mul,div_mul_cancel₀ _ rp.ne',mul_inv_cancel_left₀ pos.ne']
  have clock : foldEpsilon d R*(R^d/R)^2=1 := by unfold foldEpsilon; field_simp
  obtain ⟨A,a,b,c,_,hit⟩ := S.rescale (sq_pos_of_pos (div_pos rp pos)) unit
    ((double_zero_iff _).mp (normalized_double_zero dvd hd mm R w)).1 rp pos
  let result (W : ℝ[X]) (e : ℝ) : Prop :=
    ∃ A : DescendingMark W e σ (R^d*H) (R*z),
      A.upper=R^d*S.upper ∧ A.reference=R^d*S.reference ∧ A.lower=R^d*S.lower ∧
      A.flight.path A.time 1=R^d*S.flight.path S.time 1
  have measured : result (rescaled (normalized P d m R w) R (R^d)) (foldEpsilon d R*(R^d/R)^2) := ⟨A,a,b,c,hit⟩
  exact Eq.mp (congrArg₂ result un clock) measured

private theorem smooth_reflected (P : ℝ[X]) (d m : ℕ) (R ε : ℝ) :
    ContDiff ℝ ∞ (fun z : Controls × Plane => fieldValue (field (-normalized P d m R z.1) ε) z.2) := by
  have arg : ContDiff ℝ ∞ (fun z : Controls × Plane => z.2 0/R⁻¹) := by fun_prop
  have ev : ContDiff ℝ ∞ (fun z : Controls × Plane => P.eval (z.2 0/R⁻¹)) :=
    (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P ∞ : ContDiff ℝ ∞ P.eval).comp arg
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun z : Controls × Plane => fieldValue (field (-normalized P d m R z.1) ε) z.2 0)
    simp only [field_x,eval_neg,normalized,literal,eval_rescaled,extension,eval_add,eval_sub,eval_C_mul,eval_pow,eval_X]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Controls × Plane => fieldValue (field (-normalized P d m R z.1) ε) z.2 1)
    simp only [field_y]; fun_prop

theorem reference_continuousAt {P : ℝ[X]} {d m : ℕ} {R ε σ H b : ℝ} {w : Controls}
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (side : σ≠0)
    (F : HalfFlight (field (normalized P d m R w) ε) σ b (-H)) :
    ContinuousAt (fun a => upperReference (normalized P d m R a) ε σ H) w := by
  obtain ⟨G,_⟩ := F.exists_flip
  have G' : HalfFlight (field (-normalized P d m R w) ε) σ H (-b) := by simpa only [neg_neg] using G
  have zero := ((double_zero_iff _).mp (normalized_double_zero dvd hd mm R w)).1
  exact (continuous_lowerHit_parameter (fun a : Controls => field (-normalized P d m R a) ε) (smooth_reflected P d m R ε) G' side
    (by simp [field_x,zero,G'.upper_pos.ne']) (by simp [field_x,zero,F.upper_pos.ne'])).neg

/-- For every seed coefficient and fixed second outer coefficient in the
stated box one first outer coefficient gives an exact two-sided match
from the identical physical lower ordinate on the literal field. -/
theorem exact_reference_match {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi V : ℝ) {H : ℝ} (hp : 0<H) :
    ∀ᶠ R : ℝ in atTop, ∀ q∈Icc lo hi, ∀ v∈Icc (-V) V,
      ∃ u∈Ioo (-P.coeff (d-1)-v-1) (-P.coeff (d-1)-v+1), ∃ a : ℝ,
        Nonempty (HalfFlight (field (literal P d m R (q,u,v)) 1) 1 a (-(R^d*H))) ∧
        Nonempty (HalfFlight (field (literal P d m R (q,u,v)) 1) (-1) a (-(R^d*H))) := by
  let b := P.coeff (d-1)
  let M := |b|+|V|+1
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  filter_upwards [uniform_reference_residual dvd degree cp ed mm md lo hi M hp (by norm_num : (0:ℝ)<1/2),
    uniform_descending_marks_at dvd degree ed mm md lo hi M 0 hp D,eventually_gt_atTop (0:ℝ)] with R approx marks rp
  intro q hq v hv
  let l := -b-v-1
  let r := -b-v+1
  let I := Icc l r
  have lr : l<r := by dsimp [l,r]; linarith
  have box {x : ℝ} (hx : x∈I) : (q,x,v)∈controlBox lo hi M := by
    have ab := abs_le.mp (le_refl |b|)
    have av := le_abs_self V
    obtain ⟨xl,xr⟩ := hx
    dsimp only [l,r] at xl xr
    refine ⟨hq,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [M] <;> linarith [hv.1,hv.2,abs_nonneg b,(abs_le.mp (le_refl |b|)).1]
  let ε := foldEpsilon d R
  let f := fun x => referenceResidual (normalized P d m R (q,x,v)) ε R H
  have chooseMark {x : ℝ} (hx : x∈I) (σ : ℝ) (side : σ=1 ∨ σ= -1) :
      ∃ z, Nonempty (DescendingMark (normalized P d m R (q,x,v)) ε σ H z) := by
    obtain ⟨z,_,S,_⟩ := marks _ (box hx) σ side 0 (by simp)
    exact ⟨z,⟨S⟩⟩
  have cont : ContinuousOn f I := by
    intro x hx
    have sideCont (σ : ℝ) (side : σ=1 ∨ σ= -1) (nz : σ≠0) :
        ContinuousAt (fun x => upperReference (normalized P d m R (q,x,v)) ε σ H) x := by
      obtain ⟨_,⟨S⟩⟩ := chooseMark hx σ side
      have into : Continuous (fun y : ℝ => (q,y,v)) := by fun_prop
      exact (reference_continuousAt dvd (by omega) mm nz S.refFlight).comp (f := fun y : ℝ => (q,y,v)) (x := x) into.continuousAt
    exact (((sideCont 1 (.inl rfl) one_ne_zero).sub (sideCont (-1) (.inr rfl) (by norm_num))).mul_const R
      |>.div_const 2).continuousWithinAt
  have left := (abs_lt.mp (approx _ (box (left_mem_Icc.mpr lr.le)))).2
  have right := (abs_lt.mp (approx _ (box (right_mem_Icc.mpr lr.le)))).1
  change f l-(b+l+v)<1/2 at left
  change -(1/2)<f r-(b+r+v) at right
  have sz : (0:ℝ)∈Ioo (f l) (f r) := ⟨by linarith only [left,show b+l+v= -1 by dsimp [l]; ring],
    by linarith only [right,show b+r+v=1 by dsimp [r]; ring]⟩
  obtain ⟨u,hu,matchEq⟩ := intermediate_value_Ioo lr.le cont sz
  have pick := @chooseMark u ⟨hu.1.le,hu.2.le⟩
  obtain ⟨_,⟨S⟩⟩ := pick 1 (.inl rfl)
  obtain ⟨_,⟨T⟩⟩ := pick (-1) (.inr rfl)
  change (_-_)*R/2=0 at matchEq
  have same : S.reference=T.reference := by
    rw [show S.reference=upperReference _ _ _ _ from S.reference_eq,show T.reference=upperReference _ _ _ _ from T.reference_eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp matchEq).resolve_right (by norm_num))).resolve_right rp.ne')
  obtain ⟨J,_,j,_,_⟩ := unscale_mark dvd (by omega) mm rp (by norm_num) S
  obtain ⟨K,_,k,_,_⟩ := unscale_mark dvd (by omega) mm rp (by norm_num) T
  exact ⟨u,hu,J.reference,⟨J.refFlight⟩,by rw [j,same,← k]; exact ⟨K.refFlight⟩⟩

end SparseLienard.R48Fold
