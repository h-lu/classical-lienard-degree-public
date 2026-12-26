module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryMinimum
public import SparseLienard.PolynomialOrdinaryRate
public import SparseLienard.PreparedIncomingRate

public section

/-! Scaling the ordinary logarithmic rate to the prepared classical
field, including the physical turning coordinate of its test flight. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem HalfFlight.turnPotential_rescale {P : ℝ[X]} {ε σ h b A V : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0<ε) (p0 : P.eval 0=0) (ap : 0<A) (vp : 0<V) :
    turnPotential (rescaled P A V) (ε*(V/A)^2) σ (V*h)=A^2*turnPotential P ε σ h := by
  let G := H.rescale ap vp
  obtain ⟨t,ht,tr,_⟩ := H.unique_turn p0 he
  have pos := div_pos vp ap
  have scaled : t/(V/A)∈Ioo 0 G.time := ⟨div_pos ht.1 pos,(div_lt_div_iff_of_pos_right pos).mpr ht.2⟩
  have coord (i : Fin 2) : G.path (t/(V/A)) i=scaleState A V (H.path t) i := by
    change scaleState A V (H.path ((V/A)*(t/(V/A)))) i=_; rw [mul_div_cancel₀ _ pos.ne']
  have hits : G.path (t/(V/A)) 1=(rescaled P A V).eval (G.path (t/(V/A)) 0) := by
    rw [coord 0,coord 1,eval_rescaled]
    change V*H.path t 1=V*P.eval (A*H.path t 0/A); rw [mul_div_cancel_left₀ _ ap.ne',sub_eq_zero.mp tr]
  have scale0 : (rescaled P A V).eval 0=0 := by simp [eval_rescaled,p0]
  rw [G.turnPotential_eq (mul_pos he (sq_pos_of_pos pos)) scale0 scaled hits,H.turnPotential_eq he p0 ht (sub_eq_zero.mp tr),coord]
  change (A*H.path t 0)^2/2=_; ring

theorem prepared_positive_ordinary_rate {E Q g k w : ℝ[X]} {m : ℕ} {test b B : ℝ} (hn : 0≤test)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree) (e2 : X^2∣E) (q2 : X^2∣Q)
    (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x)
    (gd : ∀ x, x*g.eval x=E.derivative.eval x) (kd : ∀ x, x*k.eval x=Q.derivative.eval x)
    (wd : ∀ x, x*w.eval x=(X^m : ℝ[X]).derivative.eval x) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam|≤B → ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ h∈Ioc 0 test,
      let V := S^(2*m)
      let P := preparedPolynomial E Q m S b lam
      let z := (σ*(b/S),σ*(lam/S^m))
      let I := turnInwardAction (perturbedProfile E Q (X^m) z) (perturbedPolynomial g k w z)
      let start := turnPotential P 1 σ (V*h)/S^2
      ∃ y : ℝ, Nonempty (HalfFlight (field P 1) σ (V*h) y) ∧ ordinaryLimit P 1 σ<y ∧
        ∃ u≥start, (∀ v≥start, I u ≤ I v) ∧
          (∀ A≥Real.sqrt (2*start), I u=cappedInwardAction (perturbedProfile E Q (X^m) z)
            (perturbedPolynomial g k w z) (postTurnHeight (perturbedProfile E Q (X^m) z) (Real.sqrt (2*start))) A) ∧
          |-(S/V)^2*Real.log ((y-ordinaryLimit P 1 σ)/V)-I u| ≤ C/S^2 := by
  let R : ℝ[X] := X^m
  have dr : R.natDegree<E.natDegree := by simpa [R] using md
  have ro (x : ℝ) : R.eval (-x)= -R.eval x := by simp [R,odd.neg_pow]
  have r2 : X^2∣R := pow_dvd_pow X hm
  obtain ⟨C,cp,rates⟩ := polynomial_ordinary_log_rate hn e2 q2 r2 lp dp dq dr ee oq ro gd kd wd
  obtain ⟨K,_,tails⟩ := perturbed_rising_tail lp dp dq dr
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [(preparation_strength_tendsto hm).eventually rates,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop |b|,eventually_ge_atTop B] with S rate one bS BS
  intro lam bb σ side h hh
  let V := S^(2*m)
  let p := perturbedPolynomial E Q R (b/S,lam/S^m)
  let z := (σ*(b/S),σ*(lam/S^m))
  have sp := zero_lt_one.trans_le one
  have vp : 0<V := pow_pos sp _
  have strength := preparation_ratio_bounds hm one
  have he : 0<(S/V)^2 := sq_pos_of_pos strength.1
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have s1 : |b/S|≤1 := by rwa [abs_div,abs_of_pos sp,div_le_one sp]
  have s2 : |lam/S^m|≤1 := by
    rw [abs_div,abs_of_pos (pow_pos sp _),div_le_one (pow_pos sp _)]
    exact bb.trans (BS.trans (by simpa using pow_le_pow_right₀ one (show 1 ≤ m by omega)))
  have u1 : |z.1|≤1 := by rcases side with rfl|rfl <;> simpa [z] using s1
  have u2 : |z.2|≤1 := by rcases side with rfl|rfl <;> simpa [z] using s2
  obtain ⟨parity,der,slope,p2⟩ := perturbed_side_data (b/S,lam/S^m) σ side e2 q2 r2 ee oq ro gd kd wd
  have coef := div_pos lp (by norm_num : (0:ℝ)<4)
  have deg : (2:ℝ)≤E.natDegree := by exact_mod_cast dp.le
  have tail (x : ℝ) (hx : K≤x) : E.leadingCoeff/4*x^(E.natDegree:ℝ)≤p.eval (σ*x) :=
    (congrFun parity x).symm ▸ (tails x hx z u1 u2).1
  have basic := ordinary_return_limit p2 he unit coef deg tail
  let H := (basic.1 h hh.1).some
  have physical := H.rescale sp vp
  let y := V*lowerHit (field p ((S/V)^2)) σ h
  have mark : Nonempty (HalfFlight (field (rescaled p S V) ((S/V)^2*(V/S)^2)) σ (V*h) y) := ⟨physical⟩
  change X^2∣p at p2
  have tr := H.turnPotential_rescale he (show p.eval 0=0 by obtain ⟨U,e⟩ := p2; rw [e]; simp) sp vp
  have lc := ordinaryLimit_rescale p2 he unit coef deg tail sp vp
  have prep : rescaled p S V=preparedPolynomial E Q m S b lam := prepared_as_rescaled hm sp b lam
  have rest : (S/V)^2*(V/S)^2=1 := by field_simp
  change turnPotential (rescaled p S V) ((S/V)^2*(V/S)^2) σ (V*h)=S^2*turnPotential p ((S/V)^2) σ h at tr
  change ordinaryLimit (rescaled p S V) ((S/V)^2*(V/S)^2) σ=V*ordinaryLimit p ((S/V)^2) σ at lc
  rw [prep,rest] at mark tr lc
  obtain ⟨u,order,least,estimate⟩ := rate (b/S,lam/S^m) s1 s2 σ side h hh
  refine ⟨y,mark,lc.symm ▸ mul_lt_mul_of_pos_left (basic.2.2.2 h hh.1) vp,u,?_,?_,?_,?_⟩
  · rw [tr,mul_div_cancel_left₀ _ (pow_ne_zero 2 sp.ne')]; exact order
  · rw [tr,mul_div_cancel_left₀ _ (pow_ne_zero 2 sp.ne')]; exact least
  · rw [tr,mul_div_cancel_left₀ _ (pow_ne_zero 2 sp.ne')]
    intro A aR
    let q := perturbedProfile E Q R z
    let G := perturbedPolynomial g k w z
    have eq : (perturbedPolynomial E Q R z).eval=q := funext (perturbedPolynomial_eval E Q R z)
    have smooth : ContDiff ℝ 1 q := by rw [← eq]; simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (perturbedPolynomial E Q R z) 1
    have qd (x : ℝ) : HasDerivAt q (x*G.eval x) x := by
      rw [← eq]; convert! (perturbedPolynomial E Q R z).hasDerivAt x using 1
      exact (slope x).trans ((der x).trans (by simp [z]))
    have grow : Tendsto q atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop K).mono
      fun x hx => (tails x hx z u1 u2).1) ((tendsto_rpow_atTop (show (0:ℝ)<E.natDegree by exact_mod_cast (show 0<E.natDegree by omega))).const_mul_atTop coef)
    have pzero : p.eval 0=0 := by obtain ⟨U,e⟩ := p2; rw [e]; simp
    obtain ⟨τ,tau,stat,_⟩ := H.unique_turn pzero he
    have sn : 0≤turnPotential p ((S/V)^2) σ h := by rw [H.turnPotential_eq he pzero tau (sub_eq_zero.mp stat)]; positivity
    exact turn_minimum_eq_postTurnAction G smooth qd grow sn aR order least
  · dsimp only [y]; rw [lc,← mul_sub,mul_div_cancel_left₀ _ vp.ne']
    have nr := exteriorRateError_sq strength.1 (strength.2.2.trans ((div_le_one sp).mpr one))
    calc
      _ ≤ C*exteriorRateError ((S/V)^2) := estimate
      _ ≤ C*(3*(S/V)) := mul_le_mul_of_nonneg_left nr cp.le
      _ = (3*C)*(S/V) := by ring
      _ ≤ (3*C)*(1/S^2) := mul_le_mul_of_nonneg_left strength.2.1 (by positivity)
      _ = _ := by ring

end SparseLienard
