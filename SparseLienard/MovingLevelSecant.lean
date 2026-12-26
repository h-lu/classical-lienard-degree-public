module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingArc

public section

/-! Response of an observable at a regular moving scalar level. Paths of
parameters may be arbitrary nets. The moving point may coincide with its
limit infinitely often. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

private def filledSlope (f : ℝ → ℝ) (p v : ℝ) := Function.update (fun x => (f x-f p)/(x-p)) p v

private theorem filledSlope_mul (f : ℝ → ℝ) (p v x : ℝ) :
    filledSlope f p v x*(x-p)=f x-f p := by
  by_cases eq : x=p
  · subst x; simp
  · simp [filledSlope,Function.update_of_ne eq,div_mul_cancel₀ _ (sub_ne_zero.mpr eq)]

theorem moving_level_observable {ι : Type*} {l : Filter ι} {t x a : ι → ℝ} {p v b q : ℝ}
    {f g : ℝ → ℝ} (df : HasDerivAt f v p) (dg : HasDerivAt g b p) (vn : v≠0)
    (atPoint : Tendsto x l (𝓝 p)) (limit : Tendsto a l (𝓝 q))
    (nonzero : ∀ᶠ i in l, t i≠0) (level : ∀ᶠ i in l, f (x i)-f p=t i*a i) :
    Tendsto (fun i => (g (x i)-g p)/t i) l (𝓝 (b*q/v)) := by
  let U := filledSlope f p v
  let V := filledSlope g p b
  have u : Tendsto (fun i => U (x i)) l (𝓝 v) := by
    simpa [U,filledSlope,Function.comp_def] using df.continuousAt_div.tendsto.comp atPoint
  have w : Tendsto (fun i => V (x i)) l (𝓝 b) := by
    simpa [V,filledSlope,Function.comp_def] using dg.continuousAt_div.tendsto.comp atPoint
  apply ((w.mul limit).div u vn).congr'
  filter_upwards [nonzero,level,u.eventually_ne vn] with i tn eq un
  have e : U (x i)*(x i-p)=t i*a i := (filledSlope_mul f p v (x i)).trans eq
  change V (x i)*a i/U (x i)=(g (x i)-g p)/t i
  rw [← filledSlope_mul g p b (x i),div_eq_div_iff un tn]
  dsimp only [V]
  linear_combination -(filledSlope g p b (x i))*e

end SparseLienard
