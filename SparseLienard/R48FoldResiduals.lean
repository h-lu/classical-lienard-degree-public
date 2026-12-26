module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldAction
public import SparseLienard.R48FoldMatchTwo

@[expose] public section

/-! Both components of the physical exterior calibration residual on the
same coefficient box. The moving turns have physical ordinates zero and s.
The raw residuals use 2/R; division by b₁ gives the manuscript's 2α. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Filter MeasureTheory
open scoped Topology
attribute [local irreducible] field turnPotential lowerHit normalized foldEpsilon literal deficit crestPoly actionCoefficient slopeIntegral
set_option maxHeartbeats 850000

structure OuterPair (F : ℝ[X]) (ε H k : ℝ) where
  zPlus : ℝ
  zMinus : ℝ
  plus : DescendingMark F ε 1 H zPlus
  minus : DescendingMark F ε (-1) H zMinus
  plusTurn : plus.flight.path plus.time 1=0
  minusTurn : minus.flight.path minus.time 1=k

def OuterPair.logResidual {F ε H k} (B : OuterPair F ε H k) (R : ℝ) :=
  -ε*R/2*Real.log (deficit B.plus/deficit B.minus)

theorem OuterPair.referenceResidual_eq {F ε H k} (B : OuterPair F ε H k) (R : ℝ) :
    referenceResidual F ε R H=(B.plus.reference-B.minus.reference)*R/2 := by
  rw [B.plus.reference_eq,B.minus.reference_eq]; rfl

theorem OuterPair.literal_trajectories {P d m R w H s} (B : OuterPair (normalized P d m R w) (foldEpsilon d R) H (s/R^d))
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (rp : 0<R) :
    ∃ (S : DescendingMark (literal P d m R w) 1 1 (R^d*H) (R*B.zPlus))
      (T : DescendingMark (literal P d m R w) 1 (-1) (R^d*H) (R*B.zMinus)),
      S.flight.path S.time 1=0 ∧ T.flight.path T.time 1=s ∧
      S.upper=R^d*B.plus.upper ∧ S.reference=R^d*B.plus.reference ∧
      T.upper=R^d*B.minus.upper ∧ T.reference=R^d*B.minus.reference := by
  obtain ⟨S,a,b,_,hit⟩ := unscale_mark dvd hd mm rp (by norm_num) B.plus
  obtain ⟨T,c,e,_,lev⟩ := unscale_mark dvd hd mm rp (by norm_num) B.minus
  rw [B.plusTurn,mul_zero] at hit
  rw [B.minusTurn,mul_div_cancel₀ _ (pow_pos rp d).ne'] at lev
  exact ⟨S,T,hit,lev,a,b,c,e⟩

private theorem measured_side {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M h σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H z₀ : ℝ} (hp : 0<H) (D : DescendingCuts (crest d P.leadingCoeff) H)
    (loc : z₀∈Ioo D.left D.right) (zero : crest d P.leadingCoeff z₀=0) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F ε σ H z,
        S.flight.path S.time 1=h/R^d ∧ D.gap<turnPotential F ε σ S.reference-turnPotential F ε σ S.upper ∧
        |(-ε*Real.log (deficit S)-slopeIntegral g g 1 z₀)*R-σ*actionCoefficient P d w z₀|<η := by
  obtain ⟨L,full⟩ := uniform_descent_gap dvd degree cp ed mm md lo hi M |h| σ side hp D
  filter_upwards [full,uniform_radial_action degree cp ed mm md lo hi M h σ side D loc zero (half_pos ep),
    gapError_small (by omega : 3≤d) D.cut (L:ℝ) (half_pos ep),eventually_gt_atTop (0:ℝ)] with R shots variation small rp
  intro w hw
  obtain ⟨G,every⟩ := shots w hw
  obtain ⟨z,hz,S,hit,_,_,_,gap,rate⟩ := every h le_rfl
  let Q := radial P d m σ R⁻¹ w
  let I := slopeIntegral Q.derivative.divX Q.derivative.divX G.radius z
  have level : Q.eval z=h/R^d := by
    rw [show Q=(normalized P d m R w).comp (C σ*X) from radial_eq degree md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
    exact S.turning.symm.trans hit
  have same : (∫ x in G.radius..z, x*(Q.derivative.divX.eval x)^2)=I := by
    unfold I slopeIntegral
    apply intervalIntegral.integral_congr; intro x _; dsimp; ring
  rw [same] at rate
  have fromFlight := (mul_le_mul_of_nonneg_right rate rp.le).trans_lt small
  have prod (a : ℝ) : |a| * R=|a*R| := by rw [abs_mul,abs_of_pos rp]
  rw [prod] at fromFlight
  have fromAction := variation w hw G z hz level
  obtain ⟨a,b⟩ := abs_lt.mp fromFlight
  obtain ⟨c,e⟩ := abs_lt.mp fromAction
  exact ⟨z,hz,S,hit,gap,abs_lt.mpr ⟨by dsimp only [I] at a; linarith only [a,c],
    by dsimp only [I] at b; linarith only [b,e]⟩⟩

/-- For every bounded control box, the same positive reference separation
and both physical residual estimates hold at one common outer scale. -/
theorem uniform_outer_residuals {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M s : ℝ)
    {H : ℝ} (hp : 0<H) :
    ∃ D : DescendingCuts (crest d P.leadingCoeff) H, ∃ z₀∈Ioo D.left D.right,
      crest d P.leadingCoeff z₀=0 ∧ 0<D.gap ∧ ∀ η : ℝ, 0<η → ∀ᶠ R : ℝ in atTop,
      ∀ w∈controlBox lo hi M, ∃ B : OuterPair (normalized P d m R w) (foldEpsilon d R) H (s/R^d),
        B.zPlus∈Ioo D.left D.right ∧ B.zMinus∈Ioo D.left D.right ∧
        (let F := normalized P d m R w; let ε := foldEpsilon d R
         D.gap<turnPotential F ε 1 B.plus.reference-turnPotential F ε 1 B.plus.upper ∧
         D.gap<turnPotential F ε (-1) B.minus.reference-turnPotential F ε (-1) B.minus.upper) ∧
        |(B.plus.reference-B.minus.reference)*R/2-(P.coeff (d-1)+w.2.1+w.2.2)|<η ∧
        |B.logResidual R-actionCoefficient P d w z₀|<η := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  obtain ⟨z₀,loc,zero,_⟩ := crest_zero_in_cuts (by omega : 1≤d) cp D
  refine ⟨D,z₀,loc,zero,D.gap_pos,?_⟩
  intro η ep
  filter_upwards [measured_side dvd degree cp ed mm md lo hi M 0 1 (.inl rfl) hp D loc zero ep,
    measured_side dvd degree cp ed mm md lo hi M s (-1) (.inr rfl) hp D loc zero ep,
    uniform_reference_residual dvd degree cp ed mm md lo hi M hp ep] with R plus minus refs
  intro w hw
  obtain ⟨z,hz,S,hit,d₁,rate₁⟩ := plus w hw
  obtain ⟨y,hy,T,shift,d₂,rate₂⟩ := minus w hw
  let B : OuterPair (normalized P d m R w) (foldEpsilon d R) H (s/R^d) := ⟨z,y,S,T,by simpa only [zero_div] using hit,shift⟩
  refine ⟨B,hz,hy,⟨d₁,d₂⟩,B.referenceResidual_eq R ▸ refs w hw,?_⟩
  change |-(foldEpsilon d R)*R/2*Real.log (deficit S/deficit T)-_|<η
  rw [Real.log_div (deficit_pos S).ne' (deficit_pos T).ne']
  obtain ⟨a,b⟩ := abs_lt.mp rate₁
  obtain ⟨c,e⟩ := abs_lt.mp rate₂
  simp only [one_mul,neg_one_mul] at a b c e
  apply abs_lt.mpr; constructor <;> linarith only [a,b,c,e]

end SparseLienard.R48Fold
