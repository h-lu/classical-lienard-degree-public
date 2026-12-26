module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Coefficients
public import SparseLienard.RadialReciprocal

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial MeasureTheory SparseLienard
open scoped Topology

def model (m : ℕ) (a z : ℝ) := z^m*(1+a*z+z^2)

/-- Both signs of the new well have this same uniform lower bound. -/
theorem model_floor {a z : ℝ} (ap : 0 ≤ a) (zp : 0 ≤ z) (m : ℕ) {s : ℝ} (side : s=a ∨ s= -a) :
    (1-a/2)*z^m*(1+z^2) ≤ model m s z := by
  have sq := mul_nonneg ap (sq_nonneg (z-1))
  have lin : (1-a/2)*(1+z^2) ≤ 1+s*z+z^2 := by
    rcases side with rfl | rfl <;> nlinarith [mul_nonneg ap zp]
  simpa only [model, mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_of_nonneg_left lin (pow_nonneg zp m)

theorem negative_mass {m : ℕ} (hm : 2 < m) {a w : ℝ} (ap : 0 < a) (small : a < 2) (wp : 0 < w) :
    (∫ z in Ioi (0:ℝ), z*((w+model m a z)⁻¹-(w+model m (-a) z)⁻¹)) < 0 := by
  let c := 1-a/2
  have cp : 0 < c := by dsimp [c]; linarith
  have tail {s : ℝ} (side : s=a ∨ s= -a) (z : ℝ) (zp : 0 ≤ z) : c*z^m ≤ model m s z := by
    have cprod := mul_nonneg cp.le (pow_nonneg zp m)
    exact (by nlinarith [mul_nonneg cprod (sq_nonneg z)] :
      c*z^m ≤ c*z^m*(1+z^2)).trans (model_floor ap.le zp m side)
  have den {s : ℝ} (side : s=a ∨ s= -a) (z : ℝ) (zp : 0 ≤ z) : 0 < w+model m s z :=
    add_pos_of_pos_of_nonneg wp ((mul_nonneg cp.le (pow_nonneg zp m)).trans (tail side z zp))
  let f := fun (s z : ℝ) => z/(w+model m s z)
  have integrable {s : ℝ} (side : s=a ∨ s= -a) : IntegrableOn (f s) (Ioi (0:ℝ)) := by
    have cont : Continuous (model m s) := by unfold model; fun_prop
    simpa only [f,sub_neg_eq_add,add_comm] using
      radialMass_integrable cont (neg_nonpos.mpr wp.le) (fun z zp => by linarith only [den side z zp])
        cp (show (2:ℝ) < m by exact_mod_cast hm)
        (K := 0) (fun z zp => by simpa only [Real.rpow_natCast] using tail side z zp)
  have ordered (z : ℝ) (zp : 0 < z) : f a z < f (-a) z := by
    have diff : model m (-a) z < model m a z := by
      unfold model
      apply mul_lt_mul_of_pos_left _ (pow_pos zp _)
      nlinarith [mul_pos ap zp]
    exact div_lt_div_of_pos_left zp (den (.inr rfl) z zp.le) (by linarith)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun z => f (-a) z - f a z) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact sub_nonneg.mpr (ordered z hz).le
  have measured : Ioi (0:ℝ) ⊆ Function.support (fun z => f (-a) z-f a z) ∩ Ioi 0 :=
    fun z hz => ⟨(sub_pos.mpr (ordered z hz)).ne',hz⟩
  have positive := (setIntegral_pos_iff_support_of_nonneg_ae nonneg
    ((integrable (.inr rfl)).sub (integrable (.inl rfl)))).mpr
    ((isOpen_Ioi.measure_pos volume nonempty_Ioi).trans_le (measure_mono measured))
  have identity (z : ℝ) : z*((w+model m a z)⁻¹-(w+model m (-a) z)⁻¹) = -(f (-a) z - f a z) := by
    simp only [f, div_eq_mul_inv]; ring
  simpa only [identity, integral_neg, neg_lt_zero] using positive

/-- The profile update in equation (4.4) controls the two leading
coefficients separately, including the reversal of the highest odd sign. -/
def appendEven (E : ℝ[X]) (m : ℕ) (c Q : ℝ) := E + monomial (m+2) (c/Q^2)
def appendOdd (C : ℝ[X]) (m : ℕ) (β a c Q : ℝ) := C + monomial (m+1) (-β*a*c/Q)

theorem append_degrees {E C : ℝ[X]} {m : ℕ} {c a Q β : ℝ} (even_degree : E.natDegree ≤ m)
    (odd_degree : C.natDegree < m) (cp : 0 < c) (ap : 0 < a) (qp : 0 < Q)
    (sign : β=1 ∨ β= -1) :
    let E' := appendEven E m c Q
    let C' := appendOdd C m β a c Q
    E'.natDegree=m+2 ∧ 0 < E'.coeff (m+2) ∧ C'.natDegree=m+1 ∧ 0 < (-β)*C'.coeff (m+1) := by
  have ec := div_pos cp (sq_pos_of_pos qp)
  have signed : 0 < (-β)*(-β*a*c/Q) := by
    rcases sign with rfl | rfl <;> simpa [neg_div] using div_pos (mul_pos ap cp) qp
  have nz := right_ne_zero_of_mul (ne_of_gt signed)
  have et := natDegree_monomial_eq (m+2) ec.ne'
  have ct := natDegree_monomial_eq (m+1) nz
  have emax : E.natDegree < m+2 := by omega
  have cmax : C.natDegree < m+1 := by omega
  refine ⟨(natDegree_add_eq_right_of_natDegree_lt (emax.trans_eq et.symm)).trans et, ?_,
    (natDegree_add_eq_right_of_natDegree_lt (cmax.trans_eq ct.symm)).trans ct, ?_⟩
  · simpa only [appendEven, coeff_add, coeff_eq_zero_of_natDegree_lt emax, coeff_monomial_apply, ite_true, zero_add] using ec
  · simpa only [appendOdd, coeff_add, coeff_eq_zero_of_natDegree_lt cmax, coeff_monomial_apply, ite_true, zero_add] using signed

/-- The inner root of the split well at a=2 and its outer companion
solve x^d(x+1)=t and v^d(v−1)=t. -/
def rootHeight (d : ℕ) (s x : ℝ) := x^d*(x+s)
def K (d : ℕ) (s x : ℝ) := x^(d-2)*(((d:ℝ)+1)*x+d*s)
def criticalHeight (d : ℕ) : ℝ := (((d:ℝ)/(d+1))^d)/(d+1)

private theorem quadratic_bernoulli (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1+n*s+(n:ℝ)*(n-1)*s^2/2 ≤ (1+s)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+s))
    push_cast
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by positivity : 0 ≤ (n:ℝ)+1))
        (pow_nonneg hs 3)]

theorem critical_power_bounds {d : ℕ} (large : 10 ≤ d) :
    (1/3 : ℝ) < ((d:ℝ)/(d+1))^d ∧ ((d:ℝ)/(d+1))^d < 4/9 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have dt : (10:ℝ) ≤ d := by exact_mod_cast large
  have dp1 : 0 < (d:ℝ)+1 := by positivity
  let t : ℝ := 1+(d:ℝ)⁻¹
  have tp : 0 < t := by dsimp [t]; positivity
  have id : ((d:ℝ)/(d+1))^d = (t^d)⁻¹ := by
    rw [← inv_pow]
    congr 1
    dsimp [t]; field_simp
  rw [id]
  have low := quadratic_bernoulli d (inv_nonneg.mpr dp.le)
  have bound : 9/4 < 1 + (d:ℝ)*(d:ℝ)⁻¹ + (d:ℝ)*(d-1)*((d:ℝ)⁻¹)^2/2 := by
    field_simp
    nlinarith
  have lower : (9/4:ℝ) < t^d := bound.trans_le low
  have upper : t^d < 3 := Real.one_add_inv_pow_le_exp.trans_lt Real.exp_one_lt_three
  rw [← one_div, div_lt_div_iff₀ (by norm_num) (pow_pos tp _), div_lt_div_iff₀ (pow_pos tp _) (by norm_num)]
  constructor <;> linarith

private theorem inner_threshold (d : ℕ) (large : 10 ≤ d) : 5*((d:ℝ)+1)*(2/3:ℝ)^d < 1 := by
  induction d, large using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have dt : (10:ℝ) ≤ d := by exact_mod_cast hd
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (show (0:ℝ) ≤ d-1 by linarith) (pow_nonneg (by norm_num : (0:ℝ)≤2/3) d)]

theorem inner_slope_lt_one {d : ℕ} (large : 10 ≤ d) {x : ℝ} (xp : 0 ≤ x)
    (root : rootHeight d 1 x = criticalHeight d) : K d 1 x < 1 := by
  have dp : 0 < (d:ℝ)+1 := by positivity
  have bounds := critical_power_bounds large
  have eq : (x^d*(x+1))*((d:ℝ)+1) = ((d:ℝ)/(d+1))^d := (eq_div_iff dp.ne').mp root
  have xbig : 2/3 < x := by
    by_contra! small
    have mono := mul_le_mul (pow_le_pow_left₀ xp small d) (add_le_add_left small 1)
      (by linarith : 0 ≤ x+1) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) d)
    have scale := mul_le_mul_of_nonneg_right mono dp.le
    nlinarith only [inner_threshold d large, bounds.1,eq,scale]
  have shift : x^(d-2)*x^2 = x^d := by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
  have identity : x^2*K d 1 x = x^d*(((d:ℝ)+1)*x+d) := by
    unfold K; rw [← shift]; ring
  have upper : x^2*K d 1 x ≤ x^d*(x+1)*(d+1) := by
    rw [identity]; nlinarith [pow_nonneg xp d]
  have xx := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2/3) xbig
  by_contra! contra
  nlinarith only [mul_le_mul_of_nonneg_left contra (sq_nonneg x),xx,eq,upper,bounds.2]

end ClassicalLienard.Well
