module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldProfile
public import SparseLienard.IncomingScaling

@[expose] public section

/-! The normalized literal terminal fold as an exact first-order family on
both sides, with all three varying coefficients retained. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology

abbrev Controls := ℝ × ℝ × ℝ

def controlBox (lo hi M : ℝ) : Set Controls := Icc lo hi ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)

theorem compact_controlBox (lo hi M : ℝ) : IsCompact (controlBox lo hi M) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

def literal (P : ℝ[X]) (d m : ℕ) (R : ℝ) (w : Controls) :=
  extension (P+C w.1*X^m) d P.leadingCoeff R w.2.1 w.2.2

def normalized (P : ℝ[X]) (d m : ℕ) (R : ℝ) (w : Controls) :=
  rescaled (literal P d m R w) R⁻¹ (R^d)⁻¹

def foldEpsilon (d : ℕ) (R : ℝ) := (R/R^d)^2

theorem literal_double_zero {P : ℝ[X]} (dvd : X^2∣P) {d m : ℕ} (dm : 2≤d) (mm : 2 ≤ m)
    (R : ℝ) (w : Controls) : X^2∣literal P d m R w :=
  extension_double_zero (dvd_add dvd (dvd_mul_of_dvd_right (pow_dvd_pow X mm) _)) dm ..

theorem normalized_double_zero {P : ℝ[X]} (dvd : X^2∣P) {d m : ℕ} (dm : 2≤d) (mm : 2 ≤ m)
    (R : ℝ) (w : Controls) : X^2∣normalized P d m R w :=
  rescaled_double_zero (literal_double_zero dvd dm mm ..) ..

def firstJet (P : ℝ[X]) (d m : ℕ) (t : ℝ) (w : Controls) (x : ℝ) :=
  dilatedRemainder P.eraseLead (d-1) t x+w.1*t^(d-1-m)*x^m+
    w.2.1*x^(d+1)+w.2.2*x^(d+3)

theorem continuous_firstJet (P : ℝ[X]) (d m : ℕ) :
    Continuous (fun z : ℝ × Controls × ℝ => firstJet P d m z.1 z.2.1 z.2.2) := by
  unfold firstJet
  have rem : Continuous (fun z : ℝ × Controls × ℝ => dilatedRemainder P.eraseLead (d-1) z.1 z.2.2) :=
    (dilatedRemainder_continuous ..).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  fun_prop

/-- The remainder at inverse scale zero picks out precisely its top
potential coefficient, even when that coefficient vanishes. -/
theorem dilatedRemainder_at_degree {B : ℝ[X]} {n : ℕ} (deg : B.natDegree≤n) (x : ℝ) :
    dilatedRemainder B n 0 x=B.coeff n*x^n := by
  classical
  unfold dilatedRemainder
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi ne
    have lt : i<n := lt_of_le_of_ne ((le_natDegree_of_mem_supp i hi).trans deg) ne
    simp [zero_pow (by omega : n-i≠0)]
  · intro hn
    simp [notMem_support_iff.mp hn]

theorem firstJet_zero {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    (w : Controls) (x : ℝ) :
    firstJet P d m 0 w x=P.coeff (d-1)*x^(d-1)+w.2.1*x^(d+1)+w.2.2*x^(d+3) := by
  have deg := P.eraseLead_natDegree_le
  have ne : d-1≠P.natDegree := by omega
  simp [firstJet,dilatedRemainder_at_degree (show P.eraseLead.natDegree≤d-1 by omega),
    zero_pow (by omega : d-1-m≠0),P.eraseLead_coeff_of_ne _ ne]

theorem normalized_eval {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    {R : ℝ} (rp : 0<R) (w : Controls) (x : ℝ) :
    (normalized P d m R w).eval x=crest d P.leadingCoeff x+R⁻¹*firstJet P d m R⁻¹ w x := by
  have deg := P.eraseLead_natDegree_le
  have shrink := dilatedRemainder_inverse (show P.eraseLead.natDegree≤d-1 by omega) rp x
  have repr : P.eraseLead+C P.leadingCoeff*X^d=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  have eq := congrArg (Polynomial.eval (R*x)) repr
  simp only [eval_add,eval_C_mul,eval_pow,eval_X,mul_pow] at eq
  have powd : R^d=R^(d-1)*R := by rw [← pow_succ]; congr 1; omega
  have powm : R^(d-1)=R^(d-1-m)*R^m := by rw [← pow_add]; congr 1; omega
  simp only [normalized,literal,extension,eval_rescaled,div_inv_eq_mul,firstJet,shrink,crest,
    eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,show x*R=R*x by ring,mul_pow,← eq]
  simp only [pow_add,inv_pow]
  rw [powd,powm]
  field_simp
  ring

theorem crest_side {d : ℕ} (ed : Even d) (c σ x : ℝ) (side : σ=1 ∨ σ= -1) :
    crest d c (σ*x)=crest d c x := by
  rcases side with rfl | rfl
  · simp
  · simp [crest,ed.neg_pow,(ed.add (by decide : Even 8)).neg_pow]

theorem normalized_uniform {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    (ed : Even d) (lo hi M C : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      ∀ x∈Icc 0 C, |(normalized P d m R w).eval (σ*x)-crest d P.leadingCoeff x|<η := by
  let K := controlBox lo hi M ×ˢ Icc (-C) C
  let err := fun z : ℝ × Controls × ℝ => z.1*firstJet P d m z.1 z.2.1 z.2.2
  have ec : Continuous err := continuous_fst.mul (continuous_firstJet P d m)
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ z∈K, |err (t,z)|<η := by
    apply ((compact_controlBox lo hi M).prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z _
    exact ec.abs.continuousAt.eventually_lt continuousAt_const (by simpa [err] using ep)
  filter_upwards [tendsto_inv_atTop_zero.eventually small,eventually_gt_atTop (0:ℝ)] with R bound rp
  intro w hw σ side x hx
  have rad : σ*x∈Icc (-C) C := by rcases side with rfl|rfl <;> rcases hx with ⟨_,_⟩ <;> constructor <;> linarith
  rw [normalized_eval degree md rp,crest_side ed _ _ _ side,add_sub_cancel_left]
  exact bound (w,σ*x) ⟨hw,rad⟩

end SparseLienard.R48Fold
