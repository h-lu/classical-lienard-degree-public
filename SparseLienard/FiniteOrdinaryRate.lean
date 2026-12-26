module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompactTurnRate
public import SparseLienard.OrdinaryLimit

public section

/-! Logarithmic estimates for genuine squared lower-hit differences at
two finite launches. The minimization interval uses the actual turning
potentials, and all intermediate flights follow from power-tail growth. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology NNReal

theorem finite_ordinary_log_rate {P g : ℝ[X]} {ε σ c d K h β R : ℝ}
    (divisible : X^2∣P) (he : 0<ε) (unit : σ*σ=1) (cp : 0<c) (dp : 2≤d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (hp : 0<h) (hb : h<β) (rp : 0≤R)
    (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) (L : ℝ≥0)
    (bound : ∀ x∈Icc 0 R, |g.eval x|≤L) (var : ∀ x∈Icc 0 R, |g.eval 0|+(∫ r in (0:ℝ)..x, |g.derivative.eval r|)≤L)
    (radius : turnPotential P ε σ β ≤ R^2/2) (length : ε ≤ turnPotential P ε σ β-turnPotential P ε σ h) :
    let F := turnPotential P ε σ
    let b := lowerHit (field P ε) σ
    let I := turnInwardAction (fun x => P.eval (σ*x)) g
    ∃ m∈Icc (F h) (F β), (∀ u∈Icc (F h) (F β), I m ≤ I u) ∧
      |-ε*Real.log (((b β)^2-(b h)^2)/(2*ε))-I m| ≤
        Real.sqrt ε*R*L+2*(L:ℝ)^2*ε+ε*(|Real.log ε|+Real.log (max 1 (R^2/2))) := by
  have zero := ((double_zero_iff P).mp divisible).1
  have flights := (ordinary_return_limit divisible he unit cp dp tail).1
  exact compact_inward_log_rate zero he unit hb rp (fun x hx => flights x (hp.trans_le hx.1)) slope L bound var radius length

end SparseLienard
