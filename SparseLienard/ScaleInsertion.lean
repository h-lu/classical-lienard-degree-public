module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DepthConvergence

@[expose] public section

/-! Depth integrals when the leading terms are altered at a separated
scale. The old and new tests use the very same polynomials and scale. -/
noncomputable section
namespace SparseLienard
open Filter Set MeasureTheory Polynomial
open scoped Topology

/-- `P` consists of the strictly lower terms. At scale `S` the new
leading group has coefficients described by the shape `A`. -/
def insertedProfile (P : ℝ[X]) (α : ℝ) (d : ℕ) (A : ℝ → ℝ) (S x : ℝ) :=
  P.eval x+α*x^d*A (x/S)

def normalizedProfile (P : ℝ[X]) (α : ℝ) (d : ℕ) (A : ℝ → ℝ) (u x : ℝ) :=
  dilatedRemainder P d u x+α*x^d*A x

theorem normalizedProfile_value {P : ℝ[X]} {d : ℕ} (deg : P.natDegree≤d) (α : ℝ)
    (A : ℝ → ℝ) {S : ℝ} (sp : 0<S) (x : ℝ) :
    normalizedProfile P α d A S⁻¹ x = insertedProfile P α d A S (S*x)/S^d := by
  rw [normalizedProfile,dilatedRemainder_inverse deg sp,insertedProfile,
    mul_div_cancel_left₀ x sp.ne',mul_pow,add_div]
  field_simp

/-- For the lower and odd profiles a single cutoff works for all positive
scales. The positive shape need only be bounded away from zero and
dominate the absolute odd shape on the positive ray. -/
theorem insertedProfile_common_tail {P Q : ℝ[X]} {d p : ℕ} (de : P.natDegree<d)
    (dq : Q.natDegree<p) {α β m b : ℝ} (ap : 0<α) (mp : 0 < m)
    {A B : ℝ → ℝ} (floor : ∀ x≥0, m≤A x) (bound : ∀ x≥0, |B x|≤b*A x) :
    ∃ K≥(1:ℝ), ∀ S>0, ∀ r≥K,
      α/2*r^d*A (r/S) ≤ insertedProfile P α d A S r ∧
      |insertedProfile Q β p B S r| ≤ (1+|β| *b)*r^p*A (r/S) := by
  obtain ⟨K,large⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((polynomial_remainder_on_tail de (show 0<α/2*m by positivity)).and
      (polynomial_remainder_on_tail dq mp))).exists_forall_of_atTop
  refine ⟨K,(large K le_rfl).1,?_⟩
  intro S sp r kr
  obtain ⟨one,hP,hQ⟩ := large r kr
  have rp := zero_le_one.trans one
  have arg := div_nonneg rp sp.le
  have shape := floor (r/S) arg
  have even := mul_le_mul_of_nonneg_left shape (mul_nonneg (half_pos ap).le (pow_nonneg rp d))
  have odd := mul_le_mul_of_nonneg_left shape (pow_nonneg rp p)
  constructor
  · dsimp only [insertedProfile]; linarith only [(abs_le.mp hP).1,even]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg rp]
    have upper := mul_le_mul_of_nonneg_left (bound _ arg) (mul_nonneg (abs_nonneg β) (pow_nonneg rp p))
    linarith only [hQ,odd,upper]

/-- Dilation formula for the actual half-line integrals. -/
theorem depthIntegral_rescale (E Q : ℝ → ℝ) {S a b : ℝ} (sp : 0<S) (ap : 0<a) (bn : b≠0) (H : ℝ) :
    depthIntegral (fun x => E (S*x)/a) (fun x => Q (S*x)/b) H =
      a^2/(b*S^2)*depthIntegral E Q (a*H) := by
  let f := fun x : ℝ => x*Q x/(a*H+E x)^2
  have scale := integral_comp_mul_left_Ioi' f 0 sp
  rw [mul_zero,smul_eq_mul] at scale
  have eq (x : ℝ) : x*(Q (S*x)/b)/(H+E (S*x)/a)^2=(a^2/(b*S))*f (S*x) := by
    rw [show H+E (S*x)/a=(a*H+E (S*x))/a by field_simp]
    simp only [f,div_pow,div_div_eq_mul_div]; field_simp

  unfold depthIntegral
  simp_rw [eq]
  rw [integral_const_mul]
  change _=a^2/(b*S^2)*(∫ x in Ioi (0:ℝ), f x)
  rw [← scale]
  field_simp

/-- Convergence of every old depth, including the whole exterior past
the new valley. The integrable power follows from the two leading degrees. -/
theorem inserted_old_depth {P Q : ℝ[X]} {d p : ℕ} (de : P.natDegree<d) (dq : Q.natDegree<p)
    (deg : p+2<2*d) {α β m b H : ℝ} (ap : 0<α) (mp : 0 < m) (bp : 0≤b) (hp : 0<H)
    {A B : ℝ → ℝ} (Ac : Continuous A) (Bc : Continuous B) (Az : A 0=1) (Bz : B 0=1)
    (floor : ∀ x≥0, m≤A x) (bound : ∀ x≥0, |B x|≤b*A x)
    (old : ∀ x≥0, 0≤P.eval x+α*x^d) :
    Tendsto (fun S => depthIntegral (insertedProfile P α d A S) (insertedProfile Q β p B S) H)
      atTop (𝓝 (depthIntegral (fun x => P.eval x+α*x^d) (fun x => Q.eval x+β*x^p) H)) := by
  let D := fun (P : ℝ[X]) (α : ℝ) (d : ℕ) (A : ℝ → ℝ) (u x : ℝ) =>
    P.eval x+α*x^d*A (x*u)
  have cont (P : ℝ[X]) (α : ℝ) (d : ℕ) {A : ℝ → ℝ} (cc : Continuous A) :
      Continuous (fun z : ℝ × ℝ => D P α d A z.1 z.2) :=
    (P.continuous.comp continuous_snd).add ((continuous_const.mul (continuous_snd.pow _)).mul
      (cc.comp (continuous_snd.mul continuous_fst)))
  obtain ⟨K,one,tail⟩ := insertedProfile_common_tail (β := β) de dq ap mp floor bound
  have expo : (p:ℝ)+1-2*d < -1 := by exact_mod_cast (show (p:ℤ)+1-2*d < -1 by omega)
  have lim := depthIntegral_tendsto_of_power_tail (t := fun S : ℝ => S⁻¹) tendsto_inv_atTop_zero
    (cont P α d Ac) (cont Q β p Bc) (H := H) (by
      intro x hx; simpa [D,Az] using add_pos_of_pos_of_nonneg hp (old x hx))
    (zero_lt_one.trans_le one) expo (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with S sp
      intro r kr
      obtain ⟨hl,hq⟩ := tail S sp r kr
      simpa only [D,insertedProfile,div_eq_mul_inv] using
        depth_density_power_bound (zero_lt_one.trans_le (one.trans kr)) hp mp (floor _ (div_nonneg
          (zero_le_one.trans (one.trans kr)) sp.le)) (half_pos ap)
          (show 0≤1+|β| *b by positivity) hl hq)
  simpa only [D,depthIntegral,insertedProfile,mul_zero,Az,Bz,mul_one,div_eq_mul_inv] using lim

end SparseLienard
