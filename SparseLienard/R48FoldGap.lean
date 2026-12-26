module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldRadial
public import SparseLienard.R48FoldReference
public import SparseLienard.CompactCrestGeometry
public import SparseLienard.SmoothCompactBounds

@[expose] public section

/-! The logarithmic deficit to the later reference, on the whole terminal
coefficient box. Both endpoints and the common radial cut are physical. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Filter MeasureTheory
open scoped Topology NNReal
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

theorem crest_derivative {d : ℕ} (hd : 1≤d) (c x : ℝ) :
    (crestPoly d c).derivative.eval x=c*d*x^(d-1)*(1-x^8) := by
  have e : d+8-1=(d-1)+8 := by omega
  simp only [crestPoly,derivative_C_mul,derivative_sub,derivative_X_pow,eval_C_mul,eval_sub,eval_pow,eval_X]
  rw [e,pow_add]
  push_cast
  field_simp

theorem crest_curvature {d : ℕ} (hd : 1≤d) (c : ℝ) :
    (crestPoly d c).derivative.derivative.eval 1= -8*c*d := by
  have eq : (crestPoly d c).derivative.eval=(fun x : ℝ => c*d*x^(d-1)*(1-x^8)) := funext (crest_derivative hd c)
  have jet := (((hasDerivAt_pow (d-1) (1:ℝ)).const_mul (c*d)).mul
    ((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_pow 8 1))).deriv
  rw [← ((crestPoly d c).derivative.hasDerivAt (1:ℝ)).deriv,eq]
  change deriv (fun x : ℝ => c*d*x^(d-1)*(1-x^8)) 1=_ at jet
  rw [jet]; norm_num; ring

theorem regular_radial_crest {P : ℝ[X]} {d m : ℕ} (hd : 1≤d) (cp : 0<P.leadingCoeff)
    (lo hi M σ : ℝ) {H : ℝ} (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈controlBox lo hi M, Nonempty (RegularCrest (radial P d m σ t w) D.left D.cut) := by
  apply compact_regular_crest (compact_controlBox ..) (smooth_radial P d m σ) (radial_zero P d m σ)
    zero_lt_one D.beyond ((D.interval.trans D.separated).trans D.finite)
  · intro x hx ne; simpa only [crestPoly_eval] using crest_strict_max hd cp hx.1 ne
  · rw [crest_curvature hd]; have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) cp) dp
  · intro x hx; rw [crest_derivative hd]
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos cp dp) (pow_pos (zero_lt_one.trans hx.1) _))
      (sub_neg.mpr (one_lt_pow₀ hx.1 (by decide)))

def gapError (ε C L : ℝ) :=
  Real.sqrt ε*C*L+2*L^2*ε+ε*(|Real.log ε|+Real.log (max 1 (C^2/2)))+ε*|Real.log ε|

def deficit {P : ℝ[X]} {ε σ H z : ℝ} (S : DescendingMark P ε σ H z) := (S.reference^2-S.upper^2)/2

theorem deficit_pos {P : ℝ[X]} {ε σ H z : ℝ} (S : DescendingMark P ε σ H z) : 0<deficit S :=
  div_pos (sub_pos.mpr (pow_lt_pow_left₀ S.upper_lt S.flight.upper_pos.le (by decide))) (by norm_num)

/-- All shots of the bounded turning heights between the two cuts have a
unique descending level there. Their logarithmic deficits satisfy the
compact action estimate with a uniform physical length and uniform L. -/
theorem uniform_descent_gap {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∃ L : ℝ≥0, ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let Q := radial P d m σ R⁻¹ w
      ∃ G : RegularCrest Q D.left D.cut, ∀ h : ℝ, |h|≤A →
        ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F ε σ H z,
          S.flight.path S.time 1=h/R^d ∧
          (∀ x∈Icc D.left D.right, Q.eval x=h/R^d → x=z) ∧
          D.buffer<turnRadius F ε σ S.reference ∧ turnRadius F ε σ S.reference≤D.cut ∧
          D.gap<turnPotential F ε σ S.reference-turnPotential F ε σ S.upper ∧
          |-ε*Real.log (deficit S)-(∫ x in G.radius..z, x*(Q.derivative.divX.eval x)^2)|≤gapError ε D.cut L := by
  have dc := (((zero_lt_one.trans D.beyond).trans D.interval).trans D.separated).trans D.finite
  obtain ⟨L,bound⟩ := (smooth_radial P d m σ).derivPoly.divXPoly.compact_variation
    (isCompact_Icc.prod (compact_controlBox lo hi M) : IsCompact (Icc (-(1:ℝ)) 1 ×ˢ controlBox lo hi M)) dc.le
  have speed : Tendsto (fun R : ℝ => (1:ℝ)/R^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have eps : ∀ᶠ R : ℝ in atTop, foldEpsilon d R<D.gap := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(speed.pow 2).eventually_lt_const (by simpa using D.gap_pos)] with R rp small
    rwa [← Real.sq_sqrt (show 0≤foldEpsilon d R from sq_nonneg _),sqrt_foldEpsilon (by omega) rp]
  have margin := sub_pos.mpr D.barrier
  refine ⟨L,?_⟩
  filter_upwards [uniform_descending_marks_at dvd degree ed mm md lo hi M A hp D,
    tendsto_inv_atTop_zero.eventually (regular_radial_crest (m := m) (by omega : 1≤d) cp lo hi M σ D),
    normalized_uniform degree md ed lo hi M D.cut margin,eps,eventually_gt_atTop (1:ℝ)] with R marks reg close small big
  have rp := zero_lt_one.trans big
  have ti : R⁻¹∈Icc (-(1:ℝ)) 1 := ⟨by linarith only [inv_pos.mpr rp],inv_le_one_of_one_le₀ big.le⟩
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have ep : 0<foldEpsilon d R := sq_pos_of_pos (div_pos rp (pow_pos rp d))
  intro w hw
  let F := normalized P d m R w
  let Q := radial P d m σ R⁻¹ w
  let G := (reg w hw).some
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := by simp only [Q,F,radial_eq degree md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have stop : F.eval (σ*D.cut)< -H := by have h := (abs_lt.mp (close w hw σ side D.cut (right_mem_Icc.mpr dc.le))).2
                                         linarith only [h]
  have bnd := bound (R⁻¹,w) ⟨ti,hw⟩
  refine ⟨G,?_⟩
  intro h hh
  obtain ⟨z,hz,S,hit,loR,hiR,gap⟩ := marks w hw σ side h hh
  have gz := G.before.trans hz.1
  have zc := (hz.2.trans D.separated).trans D.finite
  have zval : Q.eval z=h/R^d := (coord z).trans (S.turning.symm.trans hit)
  have once (x : ℝ) (hx : x∈Icc D.left D.right) (eq : Q.eval x=h/R^d) : x=z :=
    G.strictAntiOn.injOn ⟨G.before.le.trans hx.1,hx.2.trans (D.separated.trans D.finite).le⟩ ⟨gz.le,zc.le⟩ (eq.trans zval.symm)
  have rate := crest_descent_upper_gap S.flight S.refFlight (normalized_double_zero dvd (by omega) mm R w)
    ep unit S.lower_lt G.pos.le dc stop (radial_slope dvd degree md mm ed rp w σ side) L
    (fun x hx => (bnd x hx).1) (fun x hx => (bnd x hx).2)
    (fun x hx => by rw [← coord,← coord]; exact G.maximum x ⟨hx.1,hx.2.trans (gz.trans zc).le⟩)
    (fun x hx y hy hxy => (coord y).symm.trans_le ((G.strictAntiOn.antitoneOn hx hy hxy).trans_eq (coord x)))
    (show G.radius≤turnRadius F _ σ S.upper from gz.le.trans_eq S.radius.symm) (small.trans gap).le
  change _ ∧ |_-(∫ x in G.radius..turnRadius F _ σ S.upper, x*(Q.derivative.divX.eval x)^2)|≤_ at rate
  rw [S.radius] at rate
  exact ⟨z,hz,S,hit,once,loR,hiR,gap,rate.2⟩

end SparseLienard.R48Fold
