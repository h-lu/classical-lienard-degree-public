module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalLevelSelection
public import SparseLienard.R48FoldResiduals
public import SparseLienard.R48FoldResidual

@[expose] public section

/-! Continuous physical residuals evaluated at the canonical marked launches. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential markedLaunch
set_option maxHeartbeats 700000

structure OuterPair.RegularOn {F ε H k} (B : OuterPair F ε H k) (l r : ℝ) : Prop where
  plus_loc : B.zPlus∈Ioo l r
  minus_loc : B.zMinus∈Ioo l r
  plus_fall : DescendsOn F 1 l r
  minus_fall : DescendsOn F (-1) l r

theorem regular_on_cut {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    (ed : Even d) {R H σ : ℝ} (rp : 0<R) (w : Controls) (side : σ=1 ∨ σ= -1) {E : ℝ → ℝ}
    (D : DescendingCuts E H) (G : RegularCrest (radial P d m σ R⁻¹ w) D.left D.cut) :
    DescendsOn (normalized P d m R w) σ D.left D.right := by
  intro x hx
  have neg := G.descent x ⟨G.before.trans_le hx.1,hx.2.trans (D.separated.trans D.finite).le⟩
  rw [radial_eq degree md ed rp w σ side] at neg
  simpa only [derivative_comp,derivative_C_mul,derivative_X,mul_one,eval_mul,eval_comp,eval_C,eval_X] using neg

theorem literal_smooth (P : ℝ[X]) (d m : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (fun z : Controls × ℝ => (literal P d m R z.1).eval z.2) := by
  have ev : ContDiff ℝ ∞ (fun z : Controls × ℝ => P.eval z.2) :=
    (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P ∞ : ContDiff ℝ ∞ P.eval).comp contDiff_snd
  simp only [literal,extension,eval_sub,eval_add,eval_C_mul,eval_pow,eval_X]; fun_prop

theorem normalized_smooth (P : ℝ[X]) (d m : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (fun z : Controls × ℝ => (normalized P d m R z.1).eval z.2) := by
  have into : ContDiff ℝ ∞ (fun z : Controls × ℝ => (z.1,z.2/R⁻¹)) := by fun_prop
  simp only [normalized,eval_rescaled]
  exact contDiff_const.mul ((literal_smooth P d m R).comp into)

def ascentValue (P : ℝ[X]) (r : ℝ) := let h := markedLaunch P 1 1 r
  lowerHit (field P 1) 1 h-lowerHit (field P 1) (-1) h

theorem ascentValue_eq {P : ℝ[X]} {a l r : ℝ} (S : AscendingMark P 1 a l r) :
    ascentValue P a=ascentResidual S := by
  have eq := S.right.markedLaunch_eq one_ne_zero S.right_inside (by simpa only [one_mul] using S.prescribed) S.right_turn
  unfold ascentValue ascentResidual; rw [eq]

theorem ascentValue_continuousAt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {F : A → ℝ[X]} (ev : ContDiff ℝ ∞ (fun z : A × ℝ => (F z.1).eval z.2)) (zero : ∀ p, (F p).eval 0=0)
    {p : A} {a l r : ℝ} (S : AscendingMark (F p) 1 a l r) :
    ContinuousAt (fun q => ascentValue (F q) a) p := by
  have rad := S.right.turnRadius_eq zero_lt_one (by norm_num) (zero p) S.right_inside S.right_turn
  simp only [one_mul,S.prescribed] at rad
  have launch := S.right.smooth_markedLaunch ev zero_lt_one (by norm_num) zero (r := fun _ => a) contDiffAt_const rad
  have eq := S.right.markedLaunch_eq one_ne_zero S.right_inside (by simpa only [one_mul] using S.prescribed) S.right_turn
  let X := fun q => field (F q) 1
  have smooth := smooth_parameter_field ev 1
  have side {σ b : ℝ} (G : HalfFlight (X p) σ S.height b) (sn : σ≠0) :
      ContinuousAt (fun q => lowerHit (X q) σ (markedLaunch (F q) 1 1 a)) p := by
    have hit := (smooth_lowerHit X smooth G sn (by simp [X,zero,G.upper_pos.ne'])
      (by simp [X,zero,G.lower_neg.ne])).continuousAt
    have into : ContinuousAt (fun q => (q,markedLaunch (F q) 1 1 a)) p := continuousAt_id.prodMk launch.continuousAt
    exact (eq ▸ hit : ContinuousAt (fun q : A × ℝ => lowerHit (X q.1) σ q.2) (p,markedLaunch (F p) 1 1 a)).comp (f := fun q => (q,markedLaunch (F q) 1 1 a)) (x := p) into
  exact (side S.right one_ne_zero).sub (side S.left (by norm_num))

def selectedDeficit (P : ℝ[X]) (ε σ H l r k : ℝ) :=
  ((upperReference P ε σ H)^2-(upperAtLevel P ε σ l r k)^2)/2

def selectedLog (P : ℝ[X]) (ε R H l r k : ℝ) :=
  -ε*R/2*Real.log (selectedDeficit P ε 1 H l r 0/selectedDeficit P ε (-1) H l r k)

theorem selectedDeficit_eq {P ε σ H l r k z} (S : DescendingMark P ε σ H z) (unit : σ*σ=1)
    (fall : DescendsOn P σ l r) (loc : z∈Ioo l r) (hit : S.flight.path S.time 1=k) :
    selectedDeficit P ε σ H l r k=deficit S := by
  unfold selectedDeficit deficit
  rw [S.upperAtLevel_eq unit fall loc hit,show upperReference P ε σ H=S.reference from S.reference_eq.symm]

theorem OuterPair.selectedLog_eq {P ε H k l r} (B : OuterPair P ε H k) (D : B.RegularOn l r) (R : ℝ) :
    selectedLog P ε R H l r k=B.logResidual R := by
  unfold selectedLog logResidual
  rw [selectedDeficit_eq B.plus (by norm_num) D.plus_fall D.plus_loc B.plusTurn,
    selectedDeficit_eq B.minus (by norm_num) D.minus_fall D.minus_loc B.minusTurn]

end SparseLienard.R48Fold
