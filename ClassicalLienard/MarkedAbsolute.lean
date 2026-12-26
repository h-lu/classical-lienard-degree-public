module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.AbsoluteAction
public import ClassicalLienard.CrestStrip
public import ClassicalLienard.MovingCrest

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial SparseLienard MeasureTheory
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 800000

/-- The reflected Laplace estimate at any genuine selected exterior turn.
The target may be a prescribed turn, or a shot from a fixed lower axis point. -/
theorem marked_absolute_rate {P Q : ℝ[X]} {ε σ H z l C d δ M U : ℝ}
    (S : DescendingMark P ε σ H z) (G : RegularCrest Q l C)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2*Real.sqrt ε)
    (rad : ∀ x, Q.eval x=P.eval (σ*x))
    (barrier : Q.eval C< -H) (dp : 0<d) (past : 2*d<z) (zl : l≤z) (zc : z≤C)
    (gap : 0<δ) (trough : ∀ x∈Icc 0 d, Q.eval x+δ≤Q.eval (2*d))
    (mp : 0≤M) (reg : ∀ x∈Icc 0 C, |Q.derivative.divX.eval x|≤M ∧
      |Q.derivative.divX.eval 0|+(∫ t in (0:ℝ)..x, |Q.derivative.divX.derivative.eval t|)≤M)
    (top : S.reference≤U) (refCut : turnRadius P ε σ S.reference≤C)
    (long : ε≤turnPotential P ε σ S.reference-turnPotential P ε σ S.upper) :
    let g := Q.derivative.divX
    |-ε*Real.log ((S.reference^2-S.upper^2)/(2*ε))-slopeIntegral g g G.radius z| ≤
      Real.sqrt ε*C*M+|Q.derivative.eval 0| *(((H+U)/d+d*(ε/δ))+C*M)+M^2*ε+
        ε*(|Real.log ε|+Real.log (max 1 (C^2/2))) := by
  intro g
  have nz : (-P).eval 0=0 := by simp [zero]
  have nf : |(-P).derivative.eval 0|<2*Real.sqrt ε := by simpa using focus
  have az := G.before.le.trans zl
  have cp := G.pos.trans_le (az.trans zc)
  have stop : H<(-P).eval (σ*C) := by rw [eval_neg,← rad]; linarith only [barrier]
  have ord : -S.lower<H := by linarith only [S.lower_lt]
  let B := lowerHit (field (-P) ε) σ
  have strip (h : ℝ) (hh : h∈Icc (-S.lower) H) : Nonempty (HalfFlight (field (-P) ε) σ h (B h)) := by
    obtain ⟨_,⟨F⟩⟩ := halfFlight_of_focus_barrier nz nf ep unit ((neg_pos.mpr S.flight.lower_neg).trans_le hh.1) cp (hh.2.trans_lt stop)
    dsimp only [B]; rw [lowerHit_eq F]; exact ⟨F⟩
  obtain ⟨left,_⟩ := S.flight.exists_flip
  obtain ⟨right,_⟩ := S.refFlight.exists_flip
  simp only [neg_neg] at right
  have bh : B (-S.lower)= -S.upper := lowerHit_eq left
  have bH : B H= -S.reference := lowerHit_eq right
  have height (h : ℝ) (hh : h∈Icc (-S.lower) H) : h-B h≤H+U := by
    rcases hh.2.eq_or_lt with eq|lt
    · rw [eq,bH]; linarith only [top]
    · have cmp := strict_hit_of_launch ep unit (strip h hh).some right lt
      linarith only [cmp,top,lt]
  have signSlope : (-Q).derivative.divX= -g := by
    ext i; simp only [derivative_neg,coeff_divX,coeff_neg,g]
  have both (x : ℝ) (hx : x∈Icc 0 C) : |(-Q).derivative.divX.eval x|≤M ∧
      |(-Q).derivative.divX.eval 0|+(∫ t in (0:ℝ)..x, |(-Q).derivative.divX.derivative.eval t|)≤M := by
    rw [signSlope]; simpa only [derivative_neg,eval_neg,abs_neg] using reg x hx
  have start : turnPotential (-P) ε σ (-S.lower)=z^2/2 := by
    rw [S.flight.reflected_turnPotential ep zero]
    have eq := S.flight.turnRadius_sq ep zero; rw [S.radius] at eq; linarith only [eq]
  have same : turnPotential (-P) ε σ H=turnPotential P ε σ S.reference := by
    simpa only [neg_neg] using S.refFlight.reflected_turnPotential ep zero
  have refR : 0≤turnRadius P ε σ S.reference := Real.sqrt_nonneg _
  have endPt : turnPotential (-P) ε σ H≤C^2/2 := by
    rw [same]; linarith only [S.refFlight.turnRadius_sq ep zero,pow_le_pow_left₀ refR refCut 2]
  have rate := reflected_absolute_rate (Q:= -Q) ep unit nz (fun x => by simp only [eval_neg,rad]) ord strip height G.pos.le az
    (fun x hx => by simpa only [eval_neg,neg_le_neg_iff] using G.maximum x ⟨hx.1,hx.2.trans (az.trans zc)⟩)
    (show MonotoneOn (-Q).eval (Icc G.radius C) from fun x hx y hy xy => by simpa only [eval_neg,neg_le_neg_iff] using G.strictAntiOn.antitoneOn hx hy xy)
    dp past gap (fun x hx => by simp only [eval_neg]; linarith only [trough x hx]) mp both start cp.le endPt
    (by rw [same,S.flight.reflected_turnPotential ep zero]; exact long)
  have evenSlope : slopeIntegral (-g) (-g) G.radius z=slopeIntegral g g G.radius z := by
    unfold slopeIntegral; apply intervalIntegral.integral_congr; intro t _; simp
  dsimp only at rate
  rw [signSlope,evenSlope] at rate
  change |-ε*Real.log (((B H)^2-(B (-S.lower))^2)/(2*ε))-slopeIntegral g g G.radius z| ≤ _ at rate
  simpa only [bh,bH,neg_sq,derivative_neg,eval_neg,abs_neg] using rate

end ClassicalLienard.Cap

