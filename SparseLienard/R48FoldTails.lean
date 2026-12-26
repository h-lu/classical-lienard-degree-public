module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldProfile

public section

/-! A two-sided power bound through the actual upper radial cutoff of
the terminal fold, and compact convergence back to its prescribed primitive. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter Set Polynomial
open scoped Topology

theorem extension_local {P : ℝ[X]} (d : ℕ) (c M K : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M, ∀ x∈Icc (-K) K,
      |(extension P d c R u v).eval x-P.eval x|<η := by
  let S := Icc (-K) K ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)
  have compact : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let f := fun (z : ℝ × (ℝ × ℝ × ℝ)) => z.2.2.1*z.1^2*z.2.1^(d+1)+
    z.2.2.2*z.1^4*z.2.1^(d+3)-c*(d/(d+8:ℝ))*z.1^8*z.2.1^(d+8)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ z∈S, |f (t,z)|<η := by
    apply compact.eventually_forall_of_forall_eventually
    intro z _
    exact cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa [f] using ep)
  filter_upwards [tendsto_inv_atTop_zero.eventually small] with R close
  intro u hu v hv x hx
  have val := close (x,u,v) ⟨hx,hu,hv⟩
  dsimp only [f] at val
  simp only [extension,eval_sub,eval_add,eval_C_mul,eval_pow,eval_X,div_eq_mul_inv,← inv_pow]
  convert val using 2
  ring

private theorem side_base_bound {P : ℝ[X]} {d : ℕ} (hd : 0<d) (ed : Even d) (degree : P.natDegree=d)
    {t : ℝ} (tp : 0<t) (σ : ℝ) (side : σ=1 ∨ σ= -1) :
    ∀ᶠ x : ℝ in atTop, (P.leadingCoeff-t)*x^d≤P.eval (σ*x) := by
  let B := P.eraseLead
  have deg : B.natDegree<d := by dsimp [B]; have := P.eraseLead_natDegree_le; omega
  have sn : σ≠0 := by rcases side with rfl|rfl <;> norm_num
  have comp : (B.comp (C σ*X)).natDegree<d := by simpa [natDegree_comp,natDegree_C_mul sn] using deg
  have eq : B+C P.leadingCoeff*X^d=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  have pow : ∀ x : ℝ, (σ*x)^d=x^d := by rcases side with rfl|rfl <;> simp [ed.neg_pow]
  filter_upwards [polynomial_remainder_on_tail comp tp] with x rem
  have val := congrArg (Polynomial.eval (σ*x)) eq
  simp only [eval_add,eval_C_mul,eval_pow,eval_X,pow] at val
  simp only [eval_comp,eval_C_mul,eval_X] at rem
  linarith only [val,(abs_le.mp rem).1]

theorem extension_power_cut {P : ℝ[X]} {d : ℕ} (hd : 2≤d) (ed : Even d) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (M : ℝ) :
    ∃ t>0, ∃ K≥(1:ℝ), ∀ x≥K, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      t*x^d≤P.eval (σ*x) ∧ ∀ R≥x, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
        t*x^d≤(extension P d P.leadingCoeff R u v).eval (σ*x) := by
  let c := P.leadingCoeff
  let k := c*(d/(d+8:ℝ))
  have kpos : 0<k := by dsimp [k,c]; exact mul_pos cp (div_pos (by exact_mod_cast (show 0<d by omega)) (by positivity))
  have below : k<c := by
    exact mul_lt_of_lt_one_right cp ((div_lt_one (by positivity : (0:ℝ)<d+8)).mpr (by linarith))
  let t := (c-k)/4
  have tp : 0<t := by dsimp [t]; linarith
  have plus := side_base_bound (by omega : 0<d) ed degree tp 1 (.inl rfl)
  have minus := side_base_bound (by omega : 0<d) ed degree tp (-1) (.inr rfl)
  obtain ⟨K,all⟩ := (plus.and (minus.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2*M/t))))).exists_forall_of_atTop
  refine ⟨t,tp,K,(all K le_rfl).2.2.1,?_⟩
  intro x hx σ side
  obtain ⟨p,m,one,large⟩ := all x hx
  have xp : 0<x := zero_lt_one.trans_le one
  have base : (c-t)*x^d≤P.eval (σ*x) := by rcases side with rfl|rfl; exact p; exact m
  have xn := pow_pos xp d
  have eqT : 4*t=c-k := by dsimp [t]; ring
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith : t≤c-t) xn.le) base,?_⟩
  intro R xr u hu v hv
  have rp := xp.trans_le xr
  let w := σ*x/R
  have sw : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  have wn : |w|≤1 := by simp only [w,abs_div,abs_mul,sw,one_mul,abs_of_pos xp,abs_of_pos rp]; exact (div_le_one rp).mpr xr
  have W (k : ℕ) : |w^k|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg w) wn
  have uBound := abs_le.mpr hu
  have vBound := abs_le.mpr hv
  have weight (z : ℝ) (absZ : |z|≤M) (n : ℕ) : |σ*z*w^n|≤M := by
    rw [abs_mul,abs_mul,sw,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg z) (W n)).trans absZ
  have odd := (abs_add_le (σ*u*w^2) (σ*v*w^4)).trans (add_le_add (weight u uBound 2) (weight v vBound 4))
  have prod := mul_le_mul_of_nonneg_left ((abs_le.mp odd).1) (pow_nonneg xp.le (d-1))
  have evenTerm := mul_le_mul_of_nonneg_left ((le_abs_self (w^8)).trans (W 8)) (mul_nonneg kpos.le xn.le)
  have px : x^(d-1)*x=x^d := by rw [← pow_succ]; congr 1; omega
  have negCost := mul_le_mul_of_nonneg_left ((div_le_iff₀ tp).mp large) (pow_nonneg xp.le (d-1))
  have cost : x^(d-1)*(2*M)≤t*x^d := by rw [← px]; linarith only [negCost]
  have sidePow : (σ*x)^d=x^d := by rcases side with rfl|rfl <;> simp [ed.neg_pow]
  have form : (extension P d c R u v).eval (σ*x)=P.eval (σ*x)+x^(d-1)*(σ*u*w^2+σ*v*w^4)-k*x^d*w^8 := by
    simp only [extension,k,w,eval_sub,eval_add,eval_C_mul,eval_pow,eval_X]
    simp only [pow_add,sidePow]
    rw [← px]
    rcases side with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> field_simp <;> ring
  rw [form]
  linarith only [base,prod,cost,evenTerm,mul_pos tp xn,congrArg (fun z : ℝ => z*x^d) eqT]

end SparseLienard.R48Fold

