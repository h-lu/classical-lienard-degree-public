module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.BufferedActions
public import ClassicalLienard.WellInsertion

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open Octic (largestEntry)

def incomingCost (Q g : ℝ[X]) (Y : ℝ) :=
  cappedInwardAction Q.eval g Y (largestEntry Q Y)

def upperCost (Q g : ℝ[X]) (r : ℝ) :=
  cappedInwardAction Q.eval g (postTurnHeight Q.eval r) r

/-- The intrinsic positive costs can both be read at any buffered
outer cut. The minimum to the right of the first crossing is attained
within the cut even when other folds occur farther out. -/
theorem retained_costs_at_cut {Q g : ℝ[X]} {Y a R δ : ℝ} (zero : Q.eval 0=0)
    (grow : Tendsto Q.eval atTop atTop) (yp : 0<Y) (first : FirstCrossing Q 1 Y a)
    (dp : 0<δ) (tail : ∀ x≥R, Y+δ≤Q.eval x) :
    upperCutCost Q.eval g a R=upperCost Q g a ∧
      cappedInwardAction Q.eval g Y R=incomingCost Q g Y := by
  let V := largestEntry Q Y
  obtain ⟨vp,hit,after⟩ := largest_entry_spec zero grow yp
  have value : Q.eval a=Y := by simpa using first.hit
  have pre (x : ℝ) (eq : Q.eval x=Y) : x<R := by
    by_contra! ge
    exact (lt_add_of_pos_right Y dp).not_ge ((tail x ge).trans_eq eq)
  have ar := pre a value
  have vR := pre V hit
  have floorV (x : ℝ) (hx : V≤x) : Y≤Q.eval x := hx.eq_or_lt.elim (fun e => e ▸ hit.ge) (fun lt => (after x lt).le)
  have sm : ContDiff ℝ 1 Q.eval := by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) Q 1
  obtain ⟨v,iv,atV,least⟩ := suffixMin_attained ar.le Q.continuous.continuousOn
  have floor (x : ℝ) (hx : a≤x) : Q.eval v≤Q.eval x := by
    rcases le_total x R with mid|endR
    · exact least x ⟨hx,mid⟩
    · have low := (least a (left_mem_Icc.mpr ar.le)).trans_eq value
      exact low.trans ((lt_add_of_pos_right Y dp).le.trans (tail x endR))
  have minV : IsLeast (Q.eval '' Ici a) (Q.eval v) := ⟨⟨v,iv.1,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact floor x hx⟩
  have id : postTurnHeight Q.eval a=Q.eval v := minV.csInf_eq
  constructor
  · rw [upperCutCost,upperCost,segmentMinimum_eq Q.continuous ar.le,← atV,id,
      capped_action_cut g sm first.radius.le ar.le floor]
  · exact capped_action_cut g sm vp.le vR.le floorV

/-- Stability on any family of polynomials given a single common tail
barrier. Positive tests use the literal, global incoming and upper
actions of each particular perturbed polynomial. -/
theorem stable_positive_costs {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U g : ℝ → ℝ[X]} {Y a R δ : ℝ}
    (tp : Tendsto t l (𝓝 0)) (yp : 0<Y) (rp : 0≤R) (dp : 0<δ)
    (smooth : ContDiff ℝ 1 (fun z : ℝ×ℝ => (U z.1).eval z.2))
    (dcont : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2))
    (gc : Continuous (fun z : ℝ×ℝ => (g z.1).eval z.2)) (dc : Continuous (fun z : ℝ×ℝ => (g z.1).derivative.eval z.2))
    (first : FirstCrossing (U 0) 1 Y a) (z0 : (U 0).eval 0=0)
    (grow : Tendsto (U 0).eval atTop atTop) (tail : ∀ x≥R, Y+δ≤(U 0).eval x)
    (uniform : ∀ᶠ i in l, (U (t i)).eval 0=0 ∧ Tendsto (U (t i)).eval atTop atTop ∧ ∀ x≥R, Y+δ≤(U (t i)).eval x) :
    ∃ r : ι → ℝ, Tendsto r l (𝓝 a) ∧ (∀ᶠ i in l, FirstCrossing (U (t i)) 1 Y (r i)) ∧
      Tendsto (fun i => upperCost (U (t i)) (g (t i)) (r i)) l (𝓝 (upperCost (U 0) (g 0) a)) ∧
      Tendsto (fun i => incomingCost (U (t i)) (g (t i)) Y) l (𝓝 (incomingCost (U 0) (g 0) Y)) := by
  obtain ⟨r,r0,rc,valid,up,inc⟩ := continue_cut_costs rp smooth dcont gc dc first
  have fixed := retained_costs_at_cut (g:=g 0) z0 grow yp first dp tail
  rw [fixed.1] at up
  rw [fixed.2] at inc
  have curves := tp.eventually valid
  have eq : ∀ᶠ i in l, upperCutCost (U (t i)).eval (g (t i)) (r (t i)) R=upperCost (U (t i)) (g (t i)) (r (t i)) ∧
      cappedInwardAction (U (t i)).eval (g (t i)) Y R=incomingCost (U (t i)) (g (t i)) Y := by
    filter_upwards [uniform,curves] with i z f
    exact retained_costs_at_cut z.1 z.2.1 yp f dp z.2.2
  have rl : Tendsto r (𝓝 0) (𝓝 a) := r0 ▸ rc.tendsto
  exact ⟨r ∘ t,rl.comp tp,curves,(up.comp tp).congr' (eq.mono fun _ h => h.1),
    (inc.comp tp).congr' (eq.mono fun _ h => h.2)⟩

namespace Well

def insertionFamily (P : ℝ[X]) (m : ℕ) (c s t : ℝ) :=
  P+C (s*c*t)*X^(m+1)+C (c*t^2)*X^(m+2)

def insertionWeight (g : ℝ[X]) (m : ℕ) (c s t : ℝ) :=
  g+C ((m+1:ℕ)*s*c*t)*X^(m-1)+C ((m+2:ℕ)*c*t^2)*X^m

theorem insertionFamily_inv (P : ℝ[X]) (m : ℕ) (c s R : ℝ) : insertionFamily P m c s R⁻¹=insert P m c s R := by
  simp only [insertionFamily,insert,← C_mul_X_pow_eq_monomial,div_eq_mul_inv,inv_pow]

theorem insertionWeight_spec {P g : ℝ[X]} {m : ℕ} (mp : 1 ≤ m) (base : ∀ x, x*g.eval x=P.derivative.eval x)
    (c s t x : ℝ) : x*(insertionWeight g m c s t).eval x=(insertionFamily P m c s t).derivative.eval x := by
  have e : x*x^(m-1)=x^m := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel mp]
  simp only [insertionFamily,insertionWeight,eval_add,eval_mul,eval_C,eval_pow,eval_X,derivative_add,derivative_C_mul,
    derivative_pow,derivative_X,mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [show m+2-1=m+1 by omega,pow_succ]
  linear_combination (c*s*t*((m:ℝ)+1))*e+base x

/-- The old positive upper and incoming samples under the actual
two-degree well insertion. The cutoff is derived from its uniform
global minorant, and the number of old fold windows is unrestricted. -/
theorem insert_old_positive {P g : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 2 < m) (lead : 0<P.leadingCoeff)
    (zero : P.eval 0=0) {a s Y x : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a)
    (yp : 0<Y) (first : FirstCrossing P 1 Y x) :
    let c := P.leadingCoeff
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 x) ∧ (∀ᶠ R in atTop, FirstCrossing (insert P m c s R) 1 Y (r R)) ∧
      Tendsto (fun R => upperCost (insert P m c s R) (insertionWeight g m c s R⁻¹) (r R)) atTop (𝓝 (upperCost P g x)) ∧
      Tendsto (fun R => incomingCost (insert P m c s R) (insertionWeight g m c s R⁻¹) Y) atTop (𝓝 (incomingCost P g Y)) := by
  intro c
  let U := insertionFamily P m c s
  let G := insertionWeight g m c s
  have uz : U 0=P := by simp [U,insertionFamily]
  have gz : G 0=g := by simp [G,insertionWeight]
  have norm (t z : ℝ) : (U t).eval z=P.eval z+(s*c*t)*z^(m+1)+(c*t^2)*z^(m+2) := by simp [U,insertionFamily]
  have psm : ContDiff ℝ 1 (fun z : ℝ×ℝ => P.eval z.2) := (show ContDiff ℝ 1 P.eval by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) P 1).comp contDiff_snd
  have sm : ContDiff ℝ 1 (fun z : ℝ×ℝ => (U z.1).eval z.2) := by simp only [norm]; fun_prop
  have deriv : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2) := by
    simp [U,insertionFamily,derivative_add,derivative_pow]; fun_prop
  have gc : Continuous (fun z : ℝ×ℝ => (G z.1).eval z.2) := by simp [G,insertionWeight]; fun_prop
  have dc : Continuous (fun z : ℝ×ℝ => (G z.1).derivative.eval z.2) := by
    simp [G,insertionWeight,derivative_add,derivative_pow]; fun_prop
  have grow : Tendsto P.eval atTop atTop := P.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by omega)) lead.le
  let d := (1-a/2)/2
  have dp : 0<d := by dsimp [d]; linarith only [small]
  obtain ⟨M,_,minor⟩ := insertion_minorant degree (by omega) lead ap small side
  have big := (tendsto_pow_atTop (α:=ℝ) (by omega : m≠0)).const_mul_atTop (mul_pos lead dp)
  have bound : Tendsto (fun z : ℝ => c*d*z^m-M) atTop atTop := (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-M) big)
  obtain ⟨B,tail⟩ := eventually_atTop.mp ((bound.eventually_ge_atTop (Y+1)).and
    ((grow.eventually_ge_atTop (Y+1)).and (eventually_ge_atTop (0:ℝ))))
  have uniform : ∀ᶠ R : ℝ in atTop, (U R⁻¹).eval 0=0 ∧ Tendsto (U R⁻¹).eval atTop atTop ∧ ∀ z≥B, Y+1≤(U R⁻¹).eval z := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    have id := insertionFamily_inv P m c s R
    have floor (z : ℝ) (zp : 0≤z) : c*d*z^m-M≤(U R⁻¹).eval z := (minor R rp z zp).trans_eq (congrArg (eval z) id.symm)
    refine ⟨by simp [norm,zero,zero_pow (by omega : m+2≠0)],tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0:ℝ)).mono (fun z hz => floor z hz)) bound,?_⟩
    exact fun z hz => (tail z hz).1.trans (floor z (tail z hz).2.2)
  obtain ⟨r,lim,cross,upper,incoming⟩ := stable_positive_costs (t:=fun R : ℝ => R⁻¹) (U:=U) (g:=G)
    tendsto_inv_atTop_zero yp (tail B le_rfl).2.2 zero_lt_one sm deriv gc dc (uz ▸ first) (uz ▸ zero)
    (uz ▸ grow) (fun z hz => uz ▸ (tail z hz).2.1) uniform
  simp only [U,G,insertionFamily_inv,uz,gz] at cross upper incoming
  exact ⟨r,lim,cross,upper,incoming⟩

end Well
end ClassicalLienard

