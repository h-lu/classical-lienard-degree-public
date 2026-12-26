module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.PairedAction
public import SparseLienard.UniformDescentAction
import all ClassicalLienard.PairedAction

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
open private eval_limit from ClassicalLienard.PairedAction
set_option maxHeartbeats 800000

def slopeEnergy (Q : ℝ[X]) (p z : ℝ) := slopeIntegral Q.derivative.divX Q.derivative.divX p z

/-- Uniform signed first variation with a moving common background and
two imperfect endpoint levels. The errors are relative to the odd scale. -/
theorem uniform_paired_action {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {F J : ℝ×A → ℝ[X]} (fs : SmoothPoly F) (js : SmoothPoly J)
    {E : ℝ[X]} (fixed : ∀ w, F (0,w)=E) {a z₀ l r C v : ℝ}
    (peak : ∀ x∈Icc 0 C, x≠a → E.eval x<E.eval a) (crest : E.derivative.divX.eval a=0)
    (simple : E.derivative.derivative.eval a≠0) (reg : E.derivative.eval z₀≠0)
    (unique : ∀ x∈Icc l r, E.eval x=v → x=z₀)
    (slope : ∀ x, E.derivative.eval x=x*E.derivative.divX.eval x)
    (jSlope : ∀ w∈K, ∀ x, (J (0,w)).derivative.eval x=x*(J (0,w)).derivative.divX.eval x)
    {τ t err : ℝ → ℝ} (time : Tendsto τ atTop (𝓝 0)) (tl : Tendsto t atTop (𝓝 0))
    (tn : ∀ᶠ R in atTop, t R≠0) (small : Tendsto err atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R in atTop, ∀ w∈K,
      let Q := F (τ R,w)
      let P := Q+Polynomial.C (t R)*J (τ R,w)
      ∀ p∈Icc 0 C, ∀ q∈Icc 0 C, ∀ x∈Icc l r, ∀ y∈Icc l r,
        P.eval a≤P.eval p → Q.eval a≤Q.eval q → P.derivative.eval p=0 → Q.derivative.eval q=0 →
        |(P.eval x-v)/t R|≤err R → |(Q.eval y-v)/t R|≤err R →
        |(slopeEnergy P p x-slopeEnergy Q q y)/t R-
          (radialVariation E.derivative.divX (J (0,w)) z₀-radialVariation E.derivative.divX (J (0,w)) a)|<η := by
  by_contra no
  rw [eventually_atTop] at no
  dsimp only at no
  push Not at no
  choose R high w hw p hp q hq x hx y hy pMax qMax pCrit qCrit xp yq bad using fun n : ℕ => no (n:ℝ)
  let data := fun n => (w n,(p n,q n),(x n,y n))
  let loc := K ×ˢ (Icc 0 C ×ˢ Icc 0 C) ×ˢ (Icc l r ×ˢ Icc l r)
  have kc : IsCompact loc := compact.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨⟨w₀,⟨p₁,q₁⟩,x₁,y₁⟩,mem,φ,mono,conv⟩ := kc.tendsto_subseq (x:=data)
    (fun i => ⟨hw i,⟨hp i,hq i⟩,hx i,hy i⟩)
  change Tendsto (fun n => (w (φ n),(p (φ n),q (φ n)),(x (φ n),y (φ n)))) atTop (𝓝 (w₀,(p₁,q₁),(x₁,y₁))) at conv
  simp only [nhds_prod_eq] at conv
  have large := (tendsto_atTop_mono high tendsto_natCast_atTop_atTop).comp mono.tendsto_atTop
  let s := fun n => (τ (R (φ n)),w (φ n))
  have wl : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := conv.fst
  have sl : Tendsto s atTop (𝓝 (0,w₀)) := (time.comp large).prodMk_nhds wl
  have pl : Tendsto (fun n => p (φ n)) atTop (𝓝 p₁) := conv.snd.fst.fst
  have ql : Tendsto (fun n => q (φ n)) atTop (𝓝 q₁) := conv.snd.fst.snd
  have xl : Tendsto (fun n => x (φ n)) atTop (𝓝 x₁) := conv.snd.snd.fst
  have yl : Tendsto (fun n => y (φ n)) atTop (𝓝 y₁) := conv.snd.snd.snd
  let scale := fun n => t (R (φ n))
  let Q := fun n => F (s n)
  let P := fun n => Q n+Polynomial.C (scale n)*J (s n)
  let e := fun n => ((P n).eval (x (φ n))-v)/scale n
  let d := fun n => ((Q n).eval (y (φ n))-v)/scale n
  have el : Tendsto e atTop (𝓝 0) := squeeze_zero_norm (fun n => xp (φ n)) (small.comp large)
  have dl : Tendsto d atTop (𝓝 0) := squeeze_zero_norm (fun n => yq (φ n)) (small.comp large)
  have sc : Tendsto scale atTop (𝓝 0) := tl.comp large
  have nz : ∀ᶠ n in atTop, scale n≠0 := large.eventually tn
  have evalQ {u : ℕ → ℝ} {z : ℝ} (lim : Tendsto u atTop (𝓝 z)) : Tendsto (fun n => (Q n).eval (u n)) atTop (𝓝 (E.eval z)) := by
    simpa only [fixed,Q] using eval_limit fs sl lim
  have evalP {u : ℕ → ℝ} {z : ℝ} (lim : Tendsto u atTop (𝓝 z)) : Tendsto (fun n => (P n).eval (u n)) atTop (𝓝 (E.eval z)) := by
    simpa only [P,eval_add,eval_C_mul,zero_mul,add_zero] using (evalQ lim).add (sc.mul (eval_limit js sl lim))
  have pEq : p₁=a := by
    by_contra ne
    exact (peak _ mem.2.1.1 ne).not_ge (le_of_tendsto_of_tendsto' (evalP (tendsto_const_nhds (x:=a))) (evalP pl) (fun n => pMax (φ n)))
  have qEq : q₁=a := by
    by_contra ne
    exact (peak _ mem.2.1.2 ne).not_ge (le_of_tendsto_of_tendsto' (evalQ (tendsto_const_nhds (x:=a))) (evalQ ql) (fun n => qMax (φ n)))
  have levels {u e' : ℕ → ℝ} {u₀ : ℝ} (ul : Tendsto u atTop (𝓝 u₀)) (el' : Tendsto e' atTop (𝓝 0))
      (quot : ∀ i, e' i=(u i-v)/scale i) : u₀=v := by
    have lim : Tendsto (fun i => v+scale i*e' i) atTop (𝓝 v) := by simpa using (sc.mul el').const_add v
    apply tendsto_nhds_unique ul
    apply lim.congr'
    filter_upwards [nz] with i nonzero
    rw [quot,mul_div_cancel₀ _ nonzero]; ring
  have xEq : x₁=z₀ := unique _ mem.2.2.1 (levels (evalP xl) el (fun _ => rfl))
  have yEq : y₁=z₀ := unique _ mem.2.2.2 (levels (evalQ yl) dl (fun _ => rfl))
  subst p₁; subst q₁; subst x₁; subst y₁
  have delta : Tendsto (fun n => e n-d n) atTop (𝓝 0) := by simpa using el.sub dl
  have rate := moving_action_difference fs js sl sc nz pl ql xl yl delta
    (.of_forall (fun i => by
      have a₁ := pCrit (φ i); have a₂ := qCrit (φ i)
      simp only [derivative_add,derivative_C_mul,eval_add,eval_C_mul] at a₁
      change (Q i).derivative.eval (p (φ i))-(Q i).derivative.eval (q (φ i))= -scale i*(J (s i)).derivative.eval (p (φ i))
      linarith only [a₁,a₂]))
    (nz.mono (fun i nzi => by
      dsimp only [e,d,P,eval_add,eval_C_mul]
      dsimp only [Q]; simp only [eval_add,eval_C_mul]; field_simp; ring))
    (by rwa [fixed]) (by rwa [fixed]) (by rwa [fixed]) (by simpa only [fixed] using slope) (jSlope w₀ mem.1)
  have back : Tendsto (fun n => ((0:ℝ),w (φ n))) atTop (𝓝 (0,w₀)) := tendsto_const_nhds.prodMk_nhds wl
  have variation := ((js.radialVariation_continuous E.derivative.divX z₀).continuousAt.tendsto.comp back).sub
    ((js.radialVariation_continuous E.derivative.divX a).continuousAt.tendsto.comp back)
  dsimp only at rate
  rw [fixed] at rate
  have diff := rate.sub variation
  rw [sub_self] at diff
  obtain ⟨i,near⟩ := (Metric.tendsto_nhds.mp diff η ep).exists
  exact (bad (φ i)).not_gt (by simpa only [slopeEnergy,derivative_add,derivative_C_mul,divX_add,divX_C_mul,
    Pi.sub_apply,Real.dist_eq,sub_zero,Function.comp_apply,s,scale,Q] using near)

end ClassicalLienard.Cap

