module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteFlight
public import SparseLienard.IncomingGraph
public import SparseLienard.PhysicalIncomingRay
import all SparseLienard.FiniteFlight

public section

/-! Extension of the finite-flight and incoming-cut arguments at the
pinned sparse revision to a nonzero linear coefficient. The angular
estimate uses |F'(0)| < 2√ε, which includes the paper's tilted cores. -/
noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology
open private clipped_radial_curve from SparseLienard.FiniteFlight

private def angularRate (ε L : ℝ) := (1-L/(2*Real.sqrt ε))*min ε 1

private theorem angularRate_pos {ε L : ℝ} (ep : 0 < ε) (focus : L < 2*Real.sqrt ε) :
    0 < angularRate ε L :=
  mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr focus)) (lt_min ep zero_lt_one)

private theorem angular_decrease {ε L K r y p : ℝ} (ep : 0 < ε) (lp : 0 ≤ L)
    (focus : L < 2*Real.sqrt ε) (kp : 0 ≤ K) (rp : 0 < r) (bound : |p| ≤ L*r+K*r^2) :
    ((-ε*r)*r-y*(y-p))/(r^2+y^2)-K*r+angularRate ε L ≤ 0 := by
  let a := L/(2*Real.sqrt ε)
  have ap : 0 ≤ a := div_nonneg lp (by positivity)
  have small : a < 1 := (div_lt_one (by positivity)).mpr focus
  have factor : a*(2*Real.sqrt ε) = L := div_mul_cancel₀ _ (by positivity)
  have square : (Real.sqrt ε)^2 = ε := Real.sq_sqrt ep.le
  have cross : 2*Real.sqrt ε*r* |y| ≤ ε*r^2+y^2 := by
    nlinarith only [sq_nonneg (Real.sqrt ε*r-|y|),sq_abs y,congrArg (fun v : ℝ => v*r^2) square]
  have linear : L*r* |y| ≤ a*(ε*r^2+y^2) := by
    rw [← factor]; linarith only [mul_le_mul_of_nonneg_left cross ap]
  have quad : |y| *r ≤ r^2+y^2 := by
    nlinarith [sq_nonneg (|y|-r),sq_abs y,sq_nonneg r,sq_nonneg y]
  have force : y*p ≤ a*(ε*r^2+y^2)+K*r*(r^2+y^2) := calc
    _ ≤ |y| * |p| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |y| *(L*r+K*r^2) := mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    _ ≤ _ := by linarith only [linear,mul_le_mul_of_nonneg_left quad (mul_nonneg kp rp.le)]
  have damp : min ε 1*(r^2+y^2) ≤ ε*r^2+y^2 := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left ε 1) (sq_nonneg r),
      mul_le_mul_of_nonneg_right (min_le_right ε 1) (sq_nonneg y)]
  have den : 0 < r^2+y^2 := by positivity
  have speed := mul_le_mul_of_nonneg_left damp (sub_nonneg.mpr small.le)
  change _ - _ + (1-a)*min ε 1 ≤ 0
  have := (div_le_iff₀ den).mpr (show (-ε*r)*r-y*(y-p) ≤ (K*r-(1-a)*min ε 1)*(r^2+y^2) by
    linarith only [force,speed])
  linarith only [this]

private theorem focus_residence_bound {r y q : ℝ → ℝ} {ε L K m h T : ℝ}
    (he : 0 < ε) (lp : 0 ≤ L) (focus : L < 2*Real.sqrt ε) (k : 0 ≤ K) (hm : m ≤ h) (time : 1 ≤ T)
    (r0 : r 0 = 0) (y0 : y 0 = h) (side : ∀ t ∈ Ioc 0 T, 0 < r t)
    (floorBound : ∀ t ∈ Icc 0 T, m ≤ q (r t))
    (quad : ∀ t ∈ Icc 0 T, |q (r t)| ≤ L*r t+K*(r t)^2)
    (dr : ∀ t ∈ Icc 0 T, HasDerivAt r (y t - q (r t)) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (-ε*r t) t) :
    angularRate ε L * (T-1) ≤ Real.pi + (K/ε)*(2*(h-m)) := by
  let I := Icc 0 T
  let E := fun t => (y t-m)^2+ε*(r t)^2
  have zeroI : (0:ℝ) ∈ I := ⟨le_rfl,by linarith⟩
  have energy (t : ℝ) (ht : t ∈ I) :
      HasDerivAt E (2*ε*r t*(m-q (r t))) t := by
    convert! (((dy t ht).sub_const m).pow 2).add (((dr t ht).pow 2).const_mul ε) using 1
    ring
  have decrease : AntitoneOn E I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (energy t ht).continuousAt.continuousWithinAt)
      (f' := fun t => 2*ε*r t*(m-q (r t)))
    · intro t ht; exact (energy t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (side t ⟨ht.1,ht.2.le⟩).le)
        (sub_nonpos.mpr (floorBound t ⟨ht.1.le,ht.2.le⟩))
  have height t (ht : t ∈ I) : 2*m-h ≤ y t ∧ y t ≤ h := by
    have b := decrease zeroI ht ht.1
    dsimp [E] at b
    rw [r0,y0] at b
    have absBound : |y t-m| ≤ h-m := (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hm)).mp (by
      rw [sq_abs]; nlinarith [mul_nonneg he.le (sq_nonneg (r t))])
    obtain ⟨l,u⟩ := abs_le.mp absBound
    constructor <;> linarith
  let c := angularRate ε L
  let Z := fun t => Real.arctan (y t/r t)+(K/ε)*y t+c*t
  let J := Icc 1 T
  have inI (t : ℝ) (ht : t ∈ J) : t ∈ I := ⟨by linarith [ht.1],ht.2⟩
  have pos (t : ℝ) (ht : t ∈ J) : 0 < r t := side t ⟨by linarith [ht.1],ht.2⟩
  let d := fun t => ((-ε*r t)*r t-y t*(y t-q (r t)))/((r t)^2+(y t)^2)-K*r t+c
  have derivZ t (ht : t ∈ J) : HasDerivAt Z (d t) t := by
    have h := pos t ht
    have den : (r t)^2+(y t)^2 ≠ 0 := by positivity
    convert! ((((dy t (inI t ht)).div (dr t (inI t ht)) h.ne').arctan).add
      ((dy t (inI t ht)).const_mul (K/ε))).add ((hasDerivAt_id t).const_mul c) using 1
    dsimp [d]
    field_simp
    ring
  have fall : AntitoneOn Z J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (derivZ t ht).continuousAt.continuousWithinAt) (f' := d)
    · intro t ht; exact (derivZ t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact angular_decrease he lp focus k (pos t (interior_subset ht)) (quad t (inI t (interior_subset ht)))
  have zFall := fall (left_mem_Icc.mpr time) (right_mem_Icc.mpr time) time
  have bound := mul_le_mul_of_nonneg_left (show y 1-y T ≤ 2*(h-m) by
    linarith [(height 1 ⟨by norm_num,time⟩).2,(height T ⟨by linarith,le_rfl⟩).1]) (div_nonneg k he.le)
  dsimp only [Z,c] at zFall
  linarith [Real.arctan_lt_pi_div_two (y 1/r 1),Real.neg_pi_div_two_lt_arctan (y T/r T)]

private theorem finite_focus_return {q : ℝ → ℝ} (smooth : ContDiff ℝ 1 q) (zero : q 0 = 0)
    {ε R h L K : ℝ} (he : 0 < ε) (hR : 0 < R) (hh : 0 < h) (barrier : h < q R)
    (lp : 0 ≤ L) (focus : L < 2*Real.sqrt ε) (k : 0 ≤ K)
    (quad : ∀ x ∈ Icc 0 R, |q x| ≤ L*x+K*x^2) :
    ∃ (T : ℝ) (r y : ℝ → ℝ), 0 < T ∧ r 0 = 0 ∧ y 0 = h ∧ r T = 0 ∧ y T < 0 ∧
      (∀ t ∈ Ioo 0 T, 0 < r t) ∧ ∀ t ∈ Icc 0 T,
        r t ≤ R ∧ HasDerivAt r (y t-q (r t)) t ∧ HasDerivAt y (-ε*r t) t := by
  let m := -(L*R+K*R^2)
  let c := angularRate ε L
  let delay := Real.pi+(K/ε)*(2*(h-m))
  let T := 2+delay/c
  have hm : m ≤ h := (neg_nonpos.mpr (add_nonneg (mul_nonneg lp hR.le) (mul_nonneg k (sq_nonneg R)))).trans hh.le
  have cpos : 0 < c := angularRate_pos he focus
  have dpos : 0 ≤ delay := add_nonneg Real.pi_pos.le
    (mul_nonneg (div_nonneg k he.le) (by linarith))
  have long : 1 ≤ T := by dsimp [T]; linarith [div_nonneg dpos cpos.le]
  have expired : delay < c*(T-1) := by dsimp [T]; field_simp; nlinarith
  obtain ⟨r,y,r0,y0,raw⟩ := clipped_radial_curve smooth he hR (zero_le_one.trans long) barrier
  let I := Icc 0 T
  have rc : ContinuousOn r I := fun t ht => (raw t ht).2.1.continuousAt.continuousWithinAt
  have dynamics (t : ℝ) (ht : t ∈ I) (pos : 0 ≤ r t) :
      HasDerivAt r (y t-q (r t)) t ∧ HasDerivAt y (-ε*r t) t := by
    simpa only [min_eq_right (raw t ht).1,max_eq_right pos] using (raw t ht).2
  have cross : ∃ t ∈ Ioc 0 T, r t ≤ 0 := by
    by_contra! no
    have nonneg t (ht : t ∈ I) : 0 ≤ r t := by
      rcases ht.1.eq_or_lt with e|gt
      · rw [← e,r0]
      · exact (no t ⟨gt,ht.2⟩).le
    have qbound t (ht : t ∈ I) := quad (r t) ⟨nonneg t ht,(raw t ht).1⟩
    have floorBound t (ht : t ∈ I) : m ≤ q (r t) := by
      have sq := pow_le_pow_left₀ (nonneg t ht) (raw t ht).1 2
      dsimp [m]
      linarith [(abs_le.mp (qbound t ht)).1,mul_le_mul_of_nonneg_left sq k,mul_le_mul_of_nonneg_left (raw t ht).1 lp]
    exact expired.not_ge (focus_residence_bound he lp focus k hm long r0 y0 no floorBound qbound
      (fun t ht => (dynamics t ht (nonneg t ht)).1) (fun t ht => (dynamics t ht (nonneg t ht)).2))
  have init := (dynamics 0 ⟨le_rfl,zero_le_one.trans long⟩ r0.ge).1
  rw [r0,y0,zero,sub_zero] at init
  obtain ⟨t,ht,rt,side,arr⟩ := first_zero_of_positive_departure rc r0 init hh cross
  have ok s (hs : s ∈ Icc 0 t) : 0 ≤ r s := by
    rcases hs.1.eq_or_lt with e|gt
    · rw [← e,r0]
    rcases hs.2.eq_or_lt with e|lt
    · rw [e,rt]
    exact (side s ⟨gt,lt⟩).le
  have ode s (hs : s ∈ Icc 0 t) := dynamics s ⟨hs.1,hs.2.trans ht.2⟩ (ok s hs)
  have last := (ode t ⟨ht.1.le,le_rfl⟩).1.deriv
  rw [rt,zero,sub_zero] at last
  have nonzero : y t ≠ 0 := by
    intro eq
    let F := fun z : ℝ × ℝ => (z.2-q z.1,-ε*z.1)
    have sm : ContDiff ℝ 1 F := (contDiff_snd.sub (smooth.comp contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_fst)
    let γ := fun s => (r s,y s)
    have dγ s (hs : s ∈ Icc 0 t) : HasDerivAt γ (F (γ s)) s := (ode s hs).1.prodMk (ode s hs).2
    have d₀ s : HasDerivAt (fun _ : ℝ => ((0,0):ℝ×ℝ)) (F (0,0)) s := by
      rw [show F (0,0) = 0 by ext <;> simp [F,zero]]
      exact hasDerivAt_const s ((0,0):ℝ×ℝ)
    have uniq := Hilbert16.continuousEndpointUniqueness univ F isOpen_univ sm.contDiffOn
      (Icc 0 t) ordConnected_Icc t ⟨ht.1.le,le_rfl⟩ γ (fun _ => (0,0))
      (fun s hs => (dγ s hs).continuousAt.continuousWithinAt) continuousOn_const
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun s hs => dγ s (interior_subset hs)) (fun s _ => d₀ s)
      (by dsimp [γ]; rw [rt,eq])
    have bad := congrArg Prod.snd (uniq (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1.le⟩))
    exact hh.ne' (y0 ▸ bad)
  exact ⟨t,r,y,ht.1,r0,y0,rt,(last ▸ arr).lt_of_ne nonzero,side,
    fun s hs => ⟨(raw s ⟨hs.1,hs.2.trans ht.2⟩).1,ode s hs⟩⟩


/-- A radial barrier suffices even when the primitive has a linear term. -/
theorem halfFlight_of_focus_barrier {P : ℝ[X]} (zero : P.eval 0 = 0) {ε σ h R : ℝ}
    (focus : |P.derivative.eval 0| < 2*Real.sqrt ε)
    (he : 0 < ε) (unit : σ*σ = 1) (hh : 0 < h) (hR : 0 < R) (barrier : h < P.eval (σ*R)) :
    ∃ b, Nonempty (HalfFlight (field P ε) σ h b) := by
  let lin := C (P.derivative.eval 0)*X
  have vanish : X^2 ∣ P-lin := (double_zero_iff _).mpr ⟨by simp [lin,zero],by simp [lin]⟩
  obtain ⟨Q,factor⟩ := vanish
  have eqP : P = X^2*Q+lin := sub_eq_iff_eq_add.mp factor
  let q := fun r => P.eval (σ*r)
  have sm : ContDiff ℝ 1 q := by
    have hp : ContDiff ℝ 1 P.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)
    exact hp.comp (contDiff_const.mul contDiff_id)
  have z : q 0 = 0 := by simpa [q] using zero
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (Q.continuous.comp (continuous_const.mul continuous_id) :
      Continuous (fun r : ℝ => Q.eval (σ*r))).continuousOn
  let K := max 0 M
  have quad (x : ℝ) (hx : x ∈ Icc 0 R) : |q x| ≤ |P.derivative.eval 0| *x+K*x^2 := by
    have val : q x = x^2*Q.eval (σ*x)+P.derivative.eval 0*(σ*x) := by
      change P.eval (σ*x) = _
      conv_lhs => rw [eqP]
      simp only [lin,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_pow,pow_two σ,unit,one_mul]
    have us : |σ|=1 := by rcases sq_eq_one_iff.mp ((sq σ).trans unit) with e | e <;> simp [e]
    rw [val]
    apply (abs_add_le ..).trans
    simp only [abs_mul,us,one_mul,abs_of_nonneg hx.1,abs_of_nonneg (sq_nonneg x)]
    have cap : |Q.eval (σ*x)| ≤ K := (bound x hx).trans (le_max_right 0 M)
    linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg x)]
  obtain ⟨T,r,y,tpos,r0,y0,rt,yt,side,ode⟩ :=
    finite_focus_return sm z he hR hh barrier (abs_nonneg _) focus (le_max_left 0 M) quad
  refine ⟨y T,⟨⟨T,fun t => ![σ*r t,y t],tpos,hh,yt,?_,?_,?_,?_⟩⟩⟩
  · ext i; fin_cases i <;> simp [axis,r0,y0]
  · ext i; fin_cases i <;> simp [axis,rt]
  · intro t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · simpa [q] using ((ode t ht).2.1.const_mul σ).hasDerivWithinAt (s := Icc 0 T)
    · convert! (ode t ht).2.2.hasDerivWithinAt (s := Icc 0 T) using 1
      simp
      linear_combination ε*r t*unit
  · intro t ht
    change 0 < σ*(σ*r t)
    simpa only [← mul_assoc,unit,one_mul] using side t ht

theorem halfFlight_of_coercive_focus {P : ℝ[X]} {ε σ h : ℝ} (zero : P.eval 0=0)
    (pos : 0 < ε) (focus : |P.derivative.eval 0| < 2*Real.sqrt ε)
    (unit : σ*σ=1) (hp : 0 < h) (coercive : Tendsto (fun r => P.eval (σ*r)) atTop atTop) :
    ∃ b, Nonempty (HalfFlight (field P ε) σ h b) := by
  obtain ⟨R,rp,tall⟩ := ((eventually_gt_atTop (0:ℝ)).and (coercive.eventually_gt_atTop h)).exists
  exact halfFlight_of_focus_barrier zero focus pos unit hp rp tall

end ClassicalLienard
