module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialIncomingRate
public import SparseLienard.PreparedDepth

public section

/-! Positive terminal heights under the preparation in original classical
coordinates. The shared cutoff estimates hold on the full coefficient
interval, with error smaller than the first-order scale. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem exteriorRateError_sq {v : ℝ} (vp : 0 < v) (one : v ≤ 1) :
    exteriorRateError (v^2) ≤ 3*v := by
  have bound := Real.log_le_sub_one_of_pos (inv_pos.mpr vp)
  rw [Real.log_inv] at bound
  have neg : Real.log v ≤ 0 := Real.log_nonpos vp.le one
  rw [exteriorRateError,Real.sqrt_sq vp.le,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [abs_of_nonpos (by linarith : (2:ℝ)*Real.log v ≤ 0)]
  have scale := mul_le_mul_of_nonneg_left bound (sq_nonneg v)
  have cancel : v^2*v⁻¹=v := by field_simp
  nlinarith only [scale,cancel,sq_nonneg v]

/-- The normalization of the two bounded odd coefficients in physical
coordinates. The restoring strength becomes one under the same scaling. -/
theorem prepared_as_rescaled {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m) {S : ℝ} (sp : 0 < S) (b lam : ℝ) :
    rescaled (perturbedPolynomial E Q (X^m) (b/S,lam/S^m)) S (S^(2*m)) =
      preparedPolynomial E Q m S b lam := by
  apply Polynomial.funext; intro x
  have dec : S^(2*m-1)=S^(2*m)/S := (eq_div_iff sp.ne').mpr (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])
  simp only [preparedPolynomial,eval_add,eval_rescaled,perturbedPolynomial_eval,perturbedProfile,
    eval_mul,eval_C,eval_pow,eval_X,dec,div_pow,pow_mul' S 2 m]
  field_simp

theorem IncomingGraph.unit_mark_under_scaling {P : ℝ[X]} {y : ℝ → ℝ} {S V σ h c d K : ℝ}
    (Y : IncomingGraph (fun x => P.eval (σ*x)) ((S/V)^2) h y)
    (sp : 0 < S) (vp : 0 < V) (unit : σ*σ=1) (cp : 0 < c) (hd : 1 < d)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) :
    PhysicalIncomingMark (rescaled P S V) σ (V*h) (V*y 0) := by
  have scaled : IncomingGraph (fun x => (rescaled P S V).eval (σ*x)) 1 (V*h) (fun x => V*y (x/S)) := by
    have eq : (S/V)^2*(V/S)^2=1 := by field_simp
    simpa only [eval_rescaled,mul_div_assoc,eq] using Y.rescale sp vp
  obtain ⟨time,tp,γ,_,flight,hit,mono,_,escape,level⟩ := scaled.physical_ray unit zero_le_one
    (div_pos (mul_pos vp cp) (Real.rpow_pos_of_pos sp _)) hd (rescaled_power_tail sp vp tail)
  exact ⟨time,tp,γ,flight,by simpa using hit,mono,escape,level⟩

/-- Size of the horizontal-to-vertical scale ratio of the preparation. -/
theorem preparation_ratio_bounds {m : ℕ} (hm : 2 ≤ m) {S : ℝ} (hs : 1 ≤ S) :
    0<S/S^(2*m) ∧ S/S^(2*m)≤1/S^2 ∧ S/S^(2*m)≤1/S := by
  have sp := zero_lt_one.trans_le hs
  refine ⟨div_pos sp (pow_pos sp _),?_,?_⟩
  · rw [div_le_div_iff₀ (pow_pos sp _) (sq_pos_of_pos sp),one_mul,← pow_succ']
    exact pow_le_pow_right₀ hs (by omega)
  · rw [div_le_div_iff₀ (pow_pos sp _) sp,one_mul,← sq]
    exact pow_le_pow_right₀ hs (by omega)

theorem preparation_strength_tendsto {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun S : ℝ => (S/S^(2*m))^2) atTop (𝓝[>] 0) := by
  let v := fun S : ℝ => S/S^(2*m)
  have powers := fun (S : ℝ) (hs : 1 ≤ S) => preparation_ratio_bounds hm hs
  have vlim : Tendsto v atTop (𝓝 0) := squeeze_zero'
    ((eventually_ge_atTop (1:ℝ)).mono fun S hs => (powers S hs).1.le)
    ((eventually_ge_atTop (1:ℝ)).mono fun S hs => (powers S hs).2.2)
    (by change Tendsto (fun S : ℝ => 1/S) atTop (𝓝 0); simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have epslim : Tendsto (fun S => (v S)^2) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using vlim.pow 2,(eventually_ge_atTop (1:ℝ)).mono fun S hs => sq_pos_of_pos (powers S hs).1⟩
  exact epslim

/-- One shared cut and a single constant give O(S⁻²) on both actual
incoming rays at all prescribed ordinates S^(2m)h in a compact height
window. Their gaps are measured from the ordinary limit on the same side. -/
theorem prepared_positive_incoming_rate {E Q : ℝ[X]} {m : ℕ} {test b B : ℝ} (hn : 0 ≤ test)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0 < E.leadingCoeff) (dp : 2 < E.natDegree)
    (dq : Q.natDegree < E.natDegree) (md : m < E.natDegree)
    (e2 : X^2∣E) (q2 : X^2∣Q) (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r) :
    ∃ (g k w : ℝ[X]), (∀ x, x*g.eval x=E.derivative.eval x) ∧
      (∀ x, x*k.eval x=Q.derivative.eval x) ∧ (∀ x, x*w.eval x=(X^m : ℝ[X]).derivative.eval x) ∧
      ∃ A>0, AboveHeightCut E Q (X^m) test A ∧ ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam| ≤ B →
        ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ h∈Icc 0 test,
        let P := preparedPolynomial E Q m S b lam
        let V := S^(2*m)
        let z := (σ*(b/S),σ*(lam/S^m))
        ∃ y : ℝ, PhysicalIncomingMark P σ (V*h) y ∧ y < ordinaryLimit P 1 σ ∧
          |-(S/V)^2*Real.log ((ordinaryLimit P 1 σ-y)/V)-cappedInwardAction
            (perturbedProfile E Q (X^m) z) (perturbedPolynomial g k w z) h A| ≤ C/S^2 := by
  let R : ℝ[X] := X^m
  have r2 : X^2∣R := pow_dvd_pow X hm
  have dr : R.natDegree < E.natDegree := by simpa [R] using md
  have ro (r : ℝ) : R.eval (-r)= -R.eval r := by simp [R,odd.neg_pow]
  obtain ⟨g,k,w,gd,kd,wd,A,ap,cut,C,cp,rate⟩ :=
    polynomial_incoming_log_rate hn e2 q2 r2 lp dp dq dr ee oq ro
  obtain ⟨K,_,tails⟩ := perturbed_rising_tail lp dp dq dr
  let v := fun S : ℝ => S/S^(2*m)
  have powers := fun (S : ℝ) (hs : 1 ≤ S) => preparation_ratio_bounds hm hs
  have epslim := preparation_strength_tendsto hm
  refine ⟨g,k,w,gd,kd,wd,A,ap,cut,3*C,by positivity,?_⟩
  filter_upwards [epslim.eventually rate,eventually_ge_atTop (1:ℝ),eventually_ge_atTop |b|,eventually_ge_atTop B]
    with S ok one bS BS
  intro lam l σ side h hh
  let V := S^(2*m)
  let p := perturbedPolynomial E Q R (b/S,lam/S^m)
  let z := (σ*(b/S),σ*(lam/S^m))
  have sp := zero_lt_one.trans_le one
  have vp : 0 < V := pow_pos sp _
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have s1 : |b/S| ≤ 1 := by rwa [abs_div,abs_of_pos sp,div_le_one sp]
  have s2 : |lam/S^m| ≤ 1 := by
    rw [abs_div,abs_of_pos (pow_pos sp _),div_le_one (pow_pos sp _)]
    exact l.trans (BS.trans (by simpa using (pow_le_pow_right₀ one (show 1 ≤ m by omega))))
  have z1 : |z.1| ≤ 1 := by rcases side with rfl|rfl <;> simpa [z] using s1
  have z2 : |z.2| ≤ 1 := by rcases side with rfl|rfl <;> simpa [z] using s2
  have parity (x : ℝ) : p.eval (σ*x)=perturbedProfile E Q R z x := by
    rcases side with rfl|rfl <;> simp [p,z,perturbedProfile,ee,oq,ro]
  have tail (x : ℝ) (hx : K ≤ x) : E.leadingCoeff/4*x^(E.natDegree:ℝ) ≤ p.eval (σ*x) := by
    rw [parity]; exact (tails x hx z z1 z2).1
  obtain ⟨F,estimate⟩ := ok (b/S,lam/S^m) s1 s2 σ side
  have Y := F.solves h
  have sc := prepared_as_rescaled (E := E) (Q := Q) hm sp b lam
  have coef := div_pos lp (by norm_num : (0:ℝ)<4)
  have deg : (2:ℝ) < E.natDegree := by exact_mod_cast dp
  have mark := Y.unit_mark_under_scaling sp vp unit coef (by linarith : (1:ℝ)<E.natDegree) tail
  have p2 : X^2∣p := dvd_add (dvd_add e2 (dvd_mul_of_dvd_right q2 _)) (dvd_mul_of_dvd_right r2 _)
  have lim := ordinaryLimit_rescale p2 (sq_pos_of_pos (powers S one).1) unit coef deg.le tail sp vp
  have oneRest : (v S)^2*(V/S)^2=1 := by dsimp only [v,V]; field_simp
  change ordinaryLimit (rescaled p S V) ((v S)^2*(V/S)^2) σ=V*ordinaryLimit p ((v S)^2) σ at lim
  change rescaled p S V=_ at sc
  rw [sc,oneRest] at lim
  change PhysicalIncomingMark (rescaled p S V) σ (V*h) (V*F.intercept h) at mark
  rw [sc] at mark
  have lt := Y.intercept_lt_ordinary p2 (sq_pos_of_pos (powers S one).1) unit coef deg tail
  refine ⟨V*F.intercept h,mark,lim.symm ▸ mul_lt_mul_of_pos_left lt vp,?_⟩
  rw [lim,← mul_sub,mul_div_cancel_left₀ _ vp.ne']
  have v1 := (powers S one).2.2.trans ((div_le_one sp).mpr one)
  have ub := (estimate h hh).trans (mul_le_mul_of_nonneg_left (exteriorRateError_sq (powers S one).1 v1) cp.le)
  calc
    _ ≤ C*(3*v S) := ub
    _ = (3*C)*v S := by ring
    _ ≤ (3*C)*(1/S^2) := mul_le_mul_of_nonneg_left (powers S one).2.1 (by positivity)
    _ = _ := by ring
end SparseLienard
