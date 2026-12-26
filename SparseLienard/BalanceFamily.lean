module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryBalance
public import SparseLienard.PhysicalScaleLimits

public section

/-! A single balancing coefficient works for both physical ordinary limits
and tends to the balance of the limiting polynomial. Pointwise probes use
a common power barrier on each side throughout the insertion or preparation. -/
noncomputable section
namespace SparseLienard
open Filter Polynomial
open scoped Topology

theorem family_balance {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [NeBot l] (F : ℝ[X][X])
    {u : ι → ℝ} (ul : Tendsto u l (𝓝 0)) {ε c K : ℝ} {d m : ℕ} (he : 0<ε) (cp : 0<c) (dp : 2<d)
    (hm : 2 ≤ m) (sub : m<d) (odd : Odd m) (base2 : X^2∣specialize F 0)
    (double : ∀ i, X^2∣specialize F (u i))
    (tails : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ i, ∀ x≥K, c*x^d≤(specialize F (u i)).eval (σ*x)) :
    let P := fun i => specialize F (u i)
    let b := fun i => balanceCoefficient (P i) ε m
    let b₀ := balanceCoefficient (specialize F 0) ε m
    (∀ i a, ordinaryGap (P i+C a*X^m) ε=0 ↔ a=b i) ∧
    (∀ a, ordinaryGap (specialize F 0+C a*X^m) ε=0 ↔ a=b₀) ∧
    Tendsto b l (𝓝 b₀) ∧ ∃ B>0, ∀ᶠ i in l, |b i|≤B := by
  let P := fun i => specialize F (u i)
  let D := specialize F 0
  have dr : 2<(d:ℝ) := by exact_mod_cast dp
  have mr : (m:ℝ)<d := by exact_mod_cast sub
  have tail (σ : ℝ) (side : σ=1 ∨ σ= -1) (x : ℝ) (xk : K≤x) : c*x^(d:ℝ)≤D.eval (σ*x) := by
    rw [Real.rpow_natCast]
    exact ge_of_tendsto (specialize_limit F ul (tendsto_const_nhds (x := σ*x))) (Eventually.of_forall fun i => tails σ side i x xk)
  have old := unique_ordinary_balance base2 he cp dr hm mr odd
    (by simpa using tail 1 (.inl rfl)) (by simpa using tail (-1) (.inr rfl))
  have on (i : ι) := unique_ordinary_balance (double i) he cp dr hm mr odd
    (by simpa using tails 1 (.inl rfl) i) (by simpa using tails (-1) (.inr rfl) i)
  have limits (a σ : ℝ) (side : σ=1 ∨ σ= -1) :
      Tendsto (fun i => ordinaryLimit (P i+C a*X^m) ε σ) l (𝓝 (ordinaryLimit (D+C a*X^m) ε σ)) := by
    let G := F+(C a*X^m : ℝ[X]).map C
    have eq (t : ℝ) : specialize G t=specialize F t+C a*X^m := by simp only [G,specialize_add,specialize_constant]
    have small := polynomial_remainder_on_tail (P := C |a| *X^m) ((natDegree_C_mul_X_pow_le ..).trans_lt sub) (half_pos cp)
    obtain ⟨R,all⟩ := ((eventually_ge_atTop K).and ((eventually_gt_atTop (0:ℝ)).and small)).exists_forall_of_atTop
    have bound (B : ℝ[X]) (t : ∀ x≥K, c*x^d≤B.eval (σ*x)) (x : ℝ) (xr : R≤x) :
        c/2*x^(d:ℝ)≤(B+C a*X^m).eval (σ*x) := by
      obtain ⟨k,positive,tiny⟩ := all x xr
      have sa : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
      simp only [eval_mul,eval_C,eval_pow,eval_X] at tiny
      have err := neg_abs_le (a*(σ*x)^m)
      rw [abs_mul,abs_pow,abs_mul,sa,one_mul,abs_of_pos positive] at err
      simp only [Real.rpow_natCast,eval_add,eval_mul,eval_C,eval_pow,eval_X]
      linarith only [err,(le_abs_self _).trans tiny,t x k]
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have res := polynomial_family_ordinary_limit G ul he unit (half_pos cp) dr
      (by rw [eq]; exact add_monomial_double_zero base2 hm a) (fun i => by rw [eq]; exact add_monomial_double_zero (double i) hm a)
      (by rw [eq]; exact bound D (by simpa only [Real.rpow_natCast] using tail σ side))
      (fun i => by rw [eq]; exact bound (P i) (tails σ side i))
    simpa only [eq] using res
  have probes (a : ℝ) := (limits a 1 (.inl rfl)).sub (limits a (-1) (.inr rfl))
  have lim := balance_limit_of_probes old.2.1 old.2.2.1 (.of_forall fun i => (on i).2.1)
    (.of_forall fun i => (on i).2.2.1) probes
  refine ⟨fun i => (on i).2.2.2.1,old.2.2.2.1,lim,|balanceCoefficient D ε m|+1,by positivity,?_⟩
  exact (lim.abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le

end SparseLienard
