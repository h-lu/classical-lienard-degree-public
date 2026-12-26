module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapInward
public import SparseLienard.R48FoldTails
import all SparseLienard.R48FoldTails

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
open private side_base_bound from SparseLienard.R48FoldTails

/-- A single power lower bound is valid up to the physical cut R on
both sides for every calibration in the box. -/
theorem exterior_power_cut {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (b M : ℝ) :
    ∃ t>0, ∃ K≥(1:ℝ), ∀ x≥K, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → t*x^m≤P.eval (σ*x) ∧
      ∀ R≥x, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, t*x^m≤(exterior P m j P.leadingCoeff b R w.1 w.2).eval (σ*x) := by
  let c := P.leadingCoeff
  let k := c*((m:ℝ)/(m+2))
  have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have kp : 0<k := mul_pos cp (div_pos mp (by positivity))
  have below : k<c := mul_lt_of_lt_one_right cp ((div_lt_one (by positivity : (0:ℝ) < m+2)).mpr (by linarith))
  let t := (c-k)/4
  have tp : 0<t := by dsimp [t]; linarith
  let B := 3*|M|+|b|
  have nn : 0≤B := by dsimp [B]; positivity
  obtain ⟨K,all⟩ := ((side_base_bound (by omega : 0 < m) even degree tp 1 (.inl rfl)).and
    ((side_base_bound (by omega : 0 < m) even degree tp (-1) (.inr rfl)).and
      ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop (B/t))))).exists_forall_of_atTop
  refine ⟨t,tp,K,(all K le_rfl).2.2.1,?_⟩
  intro x hx σ side
  obtain ⟨p,n,one,large⟩ := all x hx
  have xp := zero_lt_one.trans_le one
  have base : (c-t)*x^m≤P.eval (σ*x) := by rcases side with rfl|rfl; exact p; exact n
  have xpM := pow_nonneg xp.le m
  have keep : t≤c-t := by dsimp only [t]; linarith only [kp,below]
  refine ⟨(mul_le_mul_of_nonneg_right keep xpM).trans base,?_⟩
  intro R xr w hw
  let z := σ*x/R
  have rp := xp.trans_le xr
  have sn : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  have zn : |z|≤1 := by simp only [z,abs_div,abs_mul,sn,one_mul,abs_of_pos xp,abs_of_pos rp]; exact (div_le_one rp).mpr xr
  have bound (i : ℕ) : |z^i|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) zn
  have allB : |w.1+w.2-b|+|w.1|≤B := by
    dsimp only [B]
    linarith only [abs_sub (w.1+w.2) b,abs_add_le w.1 w.2,abs_le.mpr hw.1,abs_le.mpr hw.2,le_abs_self M]
  have v : |(w.1+w.2-b)*z^2-w.1*z^4|≤B := (abs_sub ..).trans (by
    rw [abs_mul,abs_mul]; exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (bound 2))
      (mul_le_of_le_one_right (abs_nonneg _) (bound 4))).trans allB)
  have q := abs_le.mp (show |(σ*x)^j*((w.1+w.2-b)*z^2-w.1*z^4)|≤x^j*B by
    rw [abs_mul,abs_pow,abs_mul,sn,one_mul,abs_of_pos xp]
    exact mul_le_mul_of_nonneg_left v (pow_nonneg xp.le j))
  have cost : x^j*B≤t*x^m := by
    have power := pow_le_pow_right₀ one (show j ≤ m-1 by omega)
    have high := (div_le_iff₀ tp).mp large
    have a := mul_le_mul_of_nonneg_left high (pow_nonneg xp.le (m-1))
    have px : x^(m-1)*x=x^m := by rw [← pow_succ]; congr 1; omega
    nlinarith only [mul_le_mul_of_nonneg_right power nn,a,congrArg (fun y : ℝ => t*y) px]
  have evenTerm := mul_le_mul_of_nonneg_left ((le_abs_self (z^2)).trans (bound 2)) (mul_nonneg kp.le xpM)
  have par : (σ*x)^m=x^m := by rcases side with rfl|rfl <;> simp [even.neg_pow]
  have fieldEq : (exterior P m j c b R w.1 w.2).eval (σ*x)=
      P.eval (σ*x)+(σ*x)^j*((w.1+w.2-b)*z^2-w.1*z^4)-k*x^m*z^2 := by
    simp only [exterior,eval_add,eval_monomial,pow_add,par,k,z]
    ring
  rw [fieldEq]
  have eq : 4*t=c-k := by dsimp [t]; ring
  nlinarith only [base,q.1,cost,evenTerm,congrArg (fun y : ℝ => y*x^m) eq,mul_nonneg tp.le xpM]

end ClassicalLienard.Cap
