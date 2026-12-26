module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UniformDescentAction

public section

/-! On a strictly rising limiting profile the largest backward drop of
a smooth perturbation is little-o of the perturbation scale. The base
slope may vanish, including at endpoints. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem uniform_rising_drop {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {J : ℝ × A → ℝ[X]} (smooth : SmoothPoly J)
    {E : ℝ[X]} {c : ℝ} (rise : StrictMonoOn E.eval (Icc 0 c))
    {t : ℝ → ℝ} (tl : Tendsto t atTop (𝓝 0)) (tp : ∀ᶠ R in atTop, 0<t R) {η : ℝ} (pos : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈K, ∀ x∈Icc 0 c, ∀ y∈Icc x c,
      let Q := E+C (t R)*J (t R,w)
      Q.eval x-Q.eval y≤η*t R := by
  by_contra no
  rw [eventually_atTop] at no
  dsimp only at no
  push Not at no
  choose R large w hw x hx y hy bad using fun n : ℕ => no (n:ℝ)
  let seq := fun n => (w n,x n,y n)
  obtain ⟨⟨w₀,x₀,y₀⟩,mem,φ,mono,conv⟩ := (compact.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
    (x := seq) (fun n => ⟨hw n,hx n,⟨(hx n).1.trans (hy n).1,(hy n).2⟩⟩)
  have esc := (tendsto_atTop_mono large tendsto_natCast_atTop_atTop).comp mono.tendsto_atTop
  have time := tl.comp esc
  change Tendsto (fun n => (w (φ n),x (φ n),y (φ n))) atTop (𝓝 (w₀,x₀,y₀)) at conv
  have wc : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := (continuous_fst : Continuous (Prod.fst : A × ℝ × ℝ → A)).continuousAt.tendsto.comp conv
  have xc : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp conv
  have yc : Tendsto (fun n => y (φ n)) atTop (𝓝 y₀) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp conv
  have jx := smooth.eval.continuous.continuousAt.tendsto.comp ((time.prodMk_nhds wc).prodMk_nhds xc)
  have jy := smooth.eval.continuous.continuousAt.tendsto.comp ((time.prodMk_nhds wc).prodMk_nhds yc)
  have elim {s : ℕ → ℝ} {z : ℝ} (sc : Tendsto s atTop (𝓝 z)) :
      Tendsto (fun n => E.eval (s n)+t (R (φ n))*(J (t (R (φ n)),w (φ n))).eval (s n)) atTop (𝓝 (E.eval z)) := by
    simpa only [Function.comp_apply,zero_mul,add_zero] using (E.continuous.continuousAt.tendsto.comp sc).add
      (time.mul (smooth.eval.continuous.continuousAt.tendsto.comp ((time.prodMk_nhds wc).prodMk_nhds sc)))
  have inequality := fun n => (bad (φ n)).le
  simp only [eval_add,eval_C_mul] at inequality
  have order := le_of_tendsto_of_tendsto' xc yc (fun n => (hy (φ n)).1)
  have remain := le_of_tendsto_of_tendsto' (time.const_mul η) ((elim xc).sub (elim yc)) inequality
  have eq : x₀=y₀ := order.eq_of_not_lt fun lt => by
    have strict := rise mem.2.1 mem.2.2 lt
    linarith only [remain,strict]
  subst y₀
  have close := (jx.sub jy).eventually_lt_const (show (J (0,w₀)).eval x₀-(J (0,w₀)).eval x₀<η by simpa only [sub_self] using pos)
  obtain ⟨n,small,positive⟩ := (close.and (esc.eventually tp)).exists
  have ordered := rise.monotoneOn (hx (φ n)) ⟨(hx (φ n)).1.trans (hy (φ n)).1,(hy (φ n)).2⟩ (hy (φ n)).1
  have failure := bad (φ n)
  simp only [eval_add,eval_C_mul] at failure
  have contradiction := mul_lt_mul_of_pos_left small positive
  change t (R (φ n))*((J (t (R (φ n)),w (φ n))).eval (x (φ n))-(J (t (R (φ n)),w (φ n))).eval (y (φ n)))<t (R (φ n))*η at contradiction
  linarith only [ordered,failure,contradiction]

end SparseLienard
