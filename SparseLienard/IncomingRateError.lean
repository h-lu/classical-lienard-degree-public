module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedCut
public import SparseLienard.IncomingAxisBound

@[expose] public section

/-! Uniform logarithmic endpoint and energy errors on a common exterior
cut. The small axis denominator is bounded from the inward ODE. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

def exteriorRateError (ε : ℝ) := Real.sqrt ε+ε*|Real.log ε|

theorem rateError_nonneg {ε : ℝ} (he : 0≤ε) : 0≤exteriorRateError ε :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg he (abs_nonneg _))

private theorem endpoint_log_error {ε M U a b : ℝ} (he : 0<ε) (mp : 0 < M)
    (hi : 1≤a) (aU : a≤U) (lo : ε/(8*M)≤b) (bU : b≤U) :
    |Real.log a-Real.log b|≤2*U+|Real.log (8*M)|+|Real.log ε| := by
  have ap := zero_lt_one.trans_le hi
  have bp := (div_pos he (by positivity : 0<8*M)).trans_le lo
  have z := Real.log_nonneg hi
  have al := (Real.log_le_sub_one_of_pos ap).trans (by linarith : a-1≤U)
  have bl := (Real.log_le_sub_one_of_pos bp).trans (by linarith : b-1≤U)
  have low := Real.log_le_log (div_pos he (by positivity : 0<8*M)) lo
  rw [Real.log_div he.ne' (by positivity : 8*M≠0)] at low
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (Real.log (8*M)),neg_le_abs (Real.log ε),
    abs_nonneg (Real.log (8*M)),abs_nonneg (Real.log ε)]

/-- The constant is chosen before both the profile and the terminal
height. Only compact profile bounds, a power tail, a local quadratic
ceiling and the variation of the radial weight are used. -/
theorem uniform_capped_action_error {c d A M T B V H : ℝ} (cp : 0<c) (deg : 2<d)
    (ap : 0<A) (mp : 0 < M) (tp : 0<T) (bn : 0≤B) (vn : 0≤V) (tall : 2*(H+1)≤c*A^d) :
    ∃ C>0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (q y : ℝ → ℝ) (g : ℝ[X]) (h : ℝ),
      IncomingGraph q ε h y → ContinuousOn q (Ici 0) → q 0=0 →
      (∀ r≥A, c*r^d≤q r) → (∀ x∈Icc 0 A, |q x|≤B) →
      (∀ x∈Icc 0 T, q x≤M*x^2) → slopeVariation g A≤V → 0≤h → h≤H →
      cappedActionError q y g ε c d A≤C*exteriorRateError ε := by
  let Z := 2/(c*(d-2))*A^(2-d)
  let U := 1+B+A+Z
  let W := 4/(c^2*(2*d-2))*A^(2-2*d)
  have zn : 0≤Z := mul_nonneg (div_nonneg (by norm_num) (mul_nonneg cp.le (by linarith))) (Real.rpow_nonneg ap.le _)
  have wn : 0≤W := mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith))) (Real.rpow_nonneg ap.le _)
  let C := W+(2*U+|Real.log (8*M)|)+(A+Z)*V+1
  have un : 0≤U := by dsimp [U]; positivity
  have cn : 0<C := by dsimp [C]; positivity
  refine ⟨C,cn,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0:ℝ)<8*M^2*T^2))] with ε ep e1 room
  have he : 0<ε := ep
  have small : ε≤1 := (show ε<(1:ℝ) from e1).le
  intro q y g h Y qc zero tail qb cone var hp hH
  have root := Real.sqrt_nonneg ε
  have rootSq := Real.sq_sqrt he.le
  have es : ε≤Real.sqrt ε := by nlinarith [Real.sqrt_le_one.mpr e1.le]
  have e2 : ε^2≤Real.sqrt ε := (by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr small)] : ε^2≤ε).trans es
  have rootA : Real.sqrt (ε*A^2)=Real.sqrt ε*A := by rw [Real.sqrt_mul he.le,Real.sqrt_sq ap.le]
  have zId : inwardTailBound ε c d A=ε*Z := by unfold inwardTailBound Z; ring
  have z1 : ε*Z≤Z := by simpa only [one_mul] using mul_le_mul_of_nonneg_right small zn
  have tH : 2*H≤c*A^d := by linarith
  have out := Y.tail_height he.le cp deg ap hH tH tail
  rw [zId] at out
  have aHi : 1≤q A-y A := by linarith [tail A le_rfl,hH, hp,Y.le_height he.le ap.le]
  have aU : q A-y A≤U := by dsimp [U]; linarith [(abs_le.mp (qb A ⟨ap.le,le_rfl⟩)).2,out.2]
  have cap := Y.capped_envelope qc he.le cp deg tail (a := 0) le_rfl ap.le ap le_rfl hH tH
  rw [cappedTailMinimum_eq_finite ap.le (qc.mono Icc_subset_Ici_self) (fun v hv => by
    have bigger := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ap.le hv (by linarith : 0≤d)) cp.le
    linarith [tail v hv]),zId] at cap
  obtain ⟨v,hv,eq,_⟩ := suffixMin_attained ap.le (qc.mono Icc_subset_Ici_self)
  have floor : -B ≤ min h (suffixMin q A 0) := le_min (by linarith) (eq ▸ (abs_le.mp (qb v hv)).1)
  have cap0 := cap.2
  simp only [zero_pow (by decide : 2≠0),sub_zero,rootA] at cap0
  have ab : Real.sqrt ε*A≤A := by simpa using mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr e1.le) ap.le
  have bU : -y 0≤U := by dsimp [U]; linarith only [floor,cap0,ab,z1]
  have logB := endpoint_log_error he mp aHi aU (Y.axis_gap_of_quadratic he mp tp.le room.le cone) bU
  have logs := mul_le_mul_of_nonneg_left logB he.le
  have coef : 0≤2*U+|Real.log (8*M)| := by positivity
  have varN := slopeVariation_nonneg g ap.le
  have errN : 0≤Real.sqrt ε*A+ε*Z := by positivity
  have vc := mul_le_mul_of_nonneg_left var errN
  have left := mul_le_mul_of_nonneg_right e2 wn
  have middle := mul_le_mul_of_nonneg_right es coef
  have right := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right es zn) vn
  have tailEq : 4*ε^2/(c^2*(2*d-2))*A^(2-2*d)=ε^2*W := by dsimp [W]; ring
  change 4*ε^2/(c^2*(2*d-2))*A^(2-2*d)+ε*|Real.log (q A-y A)-Real.log (q 0-y 0)|+
    (Real.sqrt (ε*A^2)+inwardTailBound ε c d A)*slopeVariation g A≤_
  rw [zero,zero_sub,rootA,zId,tailEq]
  have c1 : 1≤C := by dsimp [C]; linarith only [wn,coef,mul_nonneg (add_nonneg ap.le zn) vn]
  dsimp only [exteriorRateError,C] at *
  nlinarith only [left,logs,middle,vc,right,root,
    mul_le_mul_of_nonneg_right c1 (mul_nonneg he.le (abs_nonneg (Real.log ε)))]

end SparseLienard
