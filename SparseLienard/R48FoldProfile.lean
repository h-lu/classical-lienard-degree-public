module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DepthConvergence
public import SparseLienard.ScaledAscendingMark

@[expose] public section

/-! The three terminal powers of Proposition 5.6. Compact estimates include
the entire bounded two-parameter family of odd coefficients. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter Set Polynomial
open scoped Topology

def extension (P : ℝ[X]) (d : ℕ) (c R u v : ℝ) : ℝ[X] :=
  P + C (u/R^2)*X^(d+1) + C (v/R^4)*X^(d+3) - C (c*(d/(d+8:ℝ))/R^8)*X^(d+8)

def crest (d : ℕ) (c x : ℝ) := c*(x^d-(d/(d+8:ℝ))*x^(d+8))

theorem extension_double_zero {P : ℝ[X]} {d : ℕ} (dvd : X^2∣P) (hd : 2≤d) (c R u v : ℝ) :
    X^2∣extension P d c R u v :=
  dvd_sub (dvd_add (dvd_add dvd (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _))
    (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)

theorem scaled_eval {B : ℝ[X]} {d : ℕ} (deg : B.natDegree<d) {R : ℝ} (rp : 0<R) (c u v x : ℝ) :
    (extension (B+C c*X^d) d c R u v).eval (R*x)/R^d=crest d c x+
      dilatedRemainder B d R⁻¹ x+R⁻¹*(u*x^(d+1)+v*x^(d+3)) := by
  rw [dilatedRemainder_inverse deg.le rp]
  simp only [extension,crest,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,pow_add,mul_pow]
  have denom : (d:ℝ)+8≠0 := by positivity
  field_simp
  ring

theorem crest_rises {d : ℕ} (hd : 1≤d) {c : ℝ} (cp : 0<c) : StrictMonoOn (crest d c) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold crest; fun_prop)
  rw [interior_Icc]
  intro x hx
  have derivative := (((hasDerivAt_pow d x).sub ((hasDerivAt_pow (d+8) x).const_mul (d/(d+8:ℝ)))).const_mul c).deriv
  change 0<deriv (fun y : ℝ => c*(y^d-d/(d+8:ℝ)*y^(d+8))) x
  simp only [Pi.sub_apply] at derivative
  rw [derivative]
  have e : d+7=(d-1)+8 := by omega
  have denom : (d:ℝ)+8≠0 := by positivity
  have factor : c*((d:ℝ)*x^(d-1)-d/(d+8:ℝ)*((↑(d+8:ℕ):ℝ)*x^(d+8-1)))=
      c*(d:ℝ)*x^(d-1)*(1-x^8) := by
    push_cast
    rw [e,pow_add]
    field_simp
  rw [factor]
  exact mul_pos (mul_pos (mul_pos cp (by exact_mod_cast (show 0<d by omega))) (pow_pos hx.1 _))
    (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide)))

/-- Uniform scaled profile convergence up to the crest, on both halves,
with an arbitrary fixed compact bound on the odd terminal coefficients. -/
theorem scaled_profile {P : ℝ[X]} {d : ℕ} (hd : 0<d) (ed : Even d) (degree : P.natDegree=d)
    (M : ℝ) {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      ∀ x∈Icc 0 1, |(extension P d P.leadingCoeff R u v).eval (σ*(R*x))/R^d-crest d P.leadingCoeff x|<δ := by
  let B := P.eraseLead
  have deg : B.natDegree<d := by dsimp [B]; have := P.eraseLead_natDegree_le; omega
  have eq : B+C P.leadingCoeff*X^d=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  let K := Icc (-(1:ℝ)) 1 ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let error := fun (z : ℝ × (ℝ × ℝ × ℝ)) => dilatedRemainder B d z.1 z.2.1+
    z.1*(z.2.2.1*z.2.1^(d+1)+z.2.2.2*z.2.1^(d+3))
  have cont : Continuous error := by
    apply Continuous.add ((dilatedRemainder_continuous B d).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    fun_prop
  have close : ∀ᶠ t : ℝ in 𝓝 0, ∀ z∈K, |error (t,z)|<δ := by
    apply compact.eventually_forall_of_forall_eventually
    intro z _
    exact cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa [error,dilatedRemainder_zero deg] using dp)
  filter_upwards [tendsto_inv_atTop_zero.eventually close,eventually_gt_atTop (0:ℝ)] with R bound rp
  intro u hu v hv σ side x hx
  have rad : σ*x∈Icc (-1:ℝ) 1 := by rcases side with rfl|rfl <;> rcases hx with ⟨_,_⟩ <;> constructor <;> linarith
  have evenSide : crest d P.leadingCoeff (σ*x)=crest d P.leadingCoeff x := by
    rcases side with rfl|rfl
    · simp
    · simp only [crest,neg_one_mul,ed.neg_pow,(ed.add (by decide : Even 8)).neg_pow]
  have err := bound (σ*x,u,v) ⟨rad,hu,hv⟩
  dsimp only [error] at err
  have value := scaled_eval deg rp P.leadingCoeff u v (σ*x)
  rw [eq,evenSide] at value
  rw [show σ*(R*x)=R*(σ*x) by ring,value]
  convert err using 2
  ring

end SparseLienard.R48Fold

