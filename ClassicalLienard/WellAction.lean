module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Wells

@[expose] public section

/-! Retained-action comparison at the limiting shallow well a = 2.
Actions are integrals of the squared slopes divided by the radius. -/
noncomputable section
namespace ClassicalLienard.Well
open Set
open scoped Topology

private theorem root_deriv {d : ℕ} (hd : 2 ≤ d) (s x : ℝ) :
    HasDerivAt (rootHeight d s) (x*K d s x) x := by
  have p₁ : x^(d-1) = x^(d-2)*x := by rw [← pow_succ, show d-2+1=d-1 by omega]
  have p₂ : x^d = x^(d-2)*x^2 := by rw [← pow_add, Nat.sub_add_cancel hd]
  convert! (hasDerivAt_pow d x).mul ((hasDerivAt_id x).add_const s) using 1
  simp only [K,id_eq,mul_one]
  rw [p₁,p₂]
  ring

def density (d : ℕ) (s x : ℝ) := 4*(rootHeight d s x)^2*x*(K d s x)^2
private def rate (d : ℕ) (s x : ℝ) := 4*(rootHeight d s x)^2*x*K d s x

theorem density_eq_squared_slope {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (unit : s=1 ∨ s= -1) (x : ℝ) :
    density d s x = (deriv (model (2*d) (2*s)) x)^2/x := by
  have factor : model (2*d) (2*s) = fun u => (rootHeight d s u)^2 := by
    funext u
    unfold model rootHeight
    rw [Nat.mul_comm 2 d,pow_mul]
    rcases unit with rfl | rfl <;> ring
  rw [factor]
  change density d s x = (deriv (rootHeight d s ^ 2) x)^2/x
  rw [((root_deriv hd s x).pow 2).deriv]
  by_cases z : x=0
  · simp [density,z]
  · unfold density
    field_simp
    ring

private theorem rate_integral {d : ℕ} (hd : 2 ≤ d) (s l h : ℝ) :
    (∫ x in l..h, rate d s x) = (4/3) * ((rootHeight d s h)^3-(rootHeight d s l)^3) := by
  have derivative (x : ℝ) : HasDerivAt (fun u => (4/3)*(rootHeight d s u)^3) (rate d s x) x := by
    convert! ((root_deriv hd s x).pow 3).const_mul (4/3) using 1
    unfold rate; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    (by apply Continuous.intervalIntegrable; unfold rate rootHeight K; fun_prop)]
  ring

/-- For large d compare both actions to the primitive (4/3)t³. This
eliminates derivatives of inverse root branches at their endpoints. -/
theorem retained_action_large {d : ℕ} (large : 10 ≤ d) {u v : ℝ} (up : 0 < u) (vp : 1 < v)
    (plus : rootHeight d 1 u = criticalHeight d) (minus : rootHeight d (-1) v = criticalHeight d) :
    (∫ x in (0:ℝ)..u, density d 1 x) < ∫ x in (1:ℝ)..v, density d (-1) x := by
  have hd : 2 ≤ d := by omega
  have contD (s : ℝ) : Continuous (density d s) := by unfold density rootHeight K; fun_prop
  have contR (s : ℝ) : Continuous (rate d s) := by unfold rate rootHeight K; fun_prop
  have upper := inner_slope_lt_one large up.le plus
  have km (x : ℝ) (xp : 0 ≤ x) (xu : x ≤ u) : K d 1 x ≤ K d 1 u := by
    unfold K
    apply mul_le_mul (pow_le_pow_left₀ xp xu _)
    · nlinarith [mul_le_mul_of_nonneg_left xu (by positivity : 0 ≤ (d:ℝ)+1)]
    · positivity
    · positivity
  have dens (s x : ℝ) : density d s x = rate d s x*K d s x := by unfold density rate; ring
  have positive (x : ℝ) (xp : 0 < x) : 0 < rate d 1 x := by
    unfold rate rootHeight K
    positivity
  have left := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt up
    (contD 1).continuousOn (contR 1).continuousOn
    (fun x hx => by rw [dens]; exact mul_le_of_le_one_right (positive x hx.1).le ((km x hx.1.le hx.2).trans upper.le))
    ⟨u,right_mem_Icc.mpr up.le,by rw [dens]; exact mul_lt_of_lt_one_right (positive u up) upper⟩
  have right : (∫ x in (1:ℝ)..v, rate d (-1) x) ≤ ∫ x in (1:ℝ)..v, density d (-1) x := by
    apply intervalIntegral.integral_mono_on vp.le ((contR _).intervalIntegrable ..) ((contD _).intervalIntegrable ..)
    intro x hx
    have xp : 0 < x := zero_lt_one.trans_le hx.1
    have kbound : 1 ≤ K d (-1) x := by
      apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx.1)
      nlinarith [mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ (d:ℝ)+1)]
    rw [dens]
    apply le_mul_of_one_le_right _ kbound
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) xp.le) (zero_le_one.trans kbound)
  rw [rate_integral hd,plus] at left
  rw [rate_integral hd,minus] at right
  have z : rootHeight d 1 0 = 0 := by simp [rootHeight,zero_pow (by omega : d ≠ 0)]
  have atOne : rootHeight d (-1) 1 = 0 := by norm_num [rootHeight]
  rw [z] at left
  rw [atOne] at right
  exact left.trans_le right

/-- The polynomial primitive of the squared slope of
z^m(1+2s z+z²), divided by z, at the two signs s = ±1. -/
private def powerPrimitive (n : ℕ) (x : ℝ) := x^(n+1)/((n:ℝ)+1)

private theorem powerPrimitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (powerPrimitive n) (x^n) x := by
  convert! (hasDerivAt_pow (n+1) x).div_const ((n:ℝ)+1) using 1
  push_cast
  field_simp

private def primitive (d : ℕ) (s x : ℝ) :=
  let m : ℝ := 2*d
  (m^2)*powerPrimitive (4*d-3) x + (4*s*m*(m+1))*powerPrimitive (4*d-2) x +
    (4*(m+1)^2+2*m*(m+2))*powerPrimitive (4*d-1) x +
    (4*s*(m+1)*(m+2))*powerPrimitive (4*d) x + (m+2)^2*powerPrimitive (4*d+1) x

private theorem primitive_deriv_small {d : ℕ} (dl : 4 ≤ d) (dh : d ≤ 9) {s : ℝ} (unit : s=1 ∨ s= -1) (x : ℝ) :
    HasDerivAt (primitive d s) (density d s x) x := by
  let m : ℝ := 2*d
  have derivative := (((((powerPrimitive_deriv (4*d-3) x).const_mul (m^2)).add
    ((powerPrimitive_deriv (4*d-2) x).const_mul (4*s*m*(m+1)))).add
    ((powerPrimitive_deriv (4*d-1) x).const_mul (4*(m+1)^2+2*m*(m+2)))).add
    ((powerPrimitive_deriv (4*d) x).const_mul (4*s*(m+1)*(m+2)))).add
    ((powerPrimitive_deriv (4*d+1) x).const_mul ((m+2)^2))
  convert! derivative using 1
  dsimp only [m]
  rcases unit with rfl | rfl <;> interval_cases d <;> norm_num [density,rootHeight,K] <;> ring

private def endpointGrid : Fin 6 → ℕ × ℕ := ![
  (484663,1063933),(534554,1051986),(574570,1043803),
  (607498,1037847),(635144,1033317),(658736,1029755)]

private theorem endpoint_check (i : Fin 6) :
    let d := i.val+4
    let x : ℝ := (endpointGrid i).1/1000000
    let v : ℝ := (endpointGrid i).2/1000000
    let e : ℝ := 1/1000000
    rootHeight d 1 x < criticalHeight d ∧ criticalHeight d < rootHeight d 1 (x+e) ∧
    rootHeight d (-1) v < criticalHeight d ∧ criticalHeight d < rootHeight d (-1) (v+e) ∧
    primitive d 1 (x+e) - primitive d 1 0 < primitive d (-1) v - primitive d (-1) 1 ∧
    0 < x ∧ 1 < v := by
  fin_cases i <;> norm_num [endpointGrid,rootHeight,criticalHeight,primitive,powerPrimitive]

private theorem retained_small (i : Fin 6) :
    let d := i.val+4
    ∃ u v : ℝ, 0 < u ∧ 1 < v ∧ rootHeight d 1 u = criticalHeight d ∧
      rootHeight d (-1) v = criticalHeight d ∧
      (∫ x in (0:ℝ)..u, density d 1 x) < ∫ x in (1:ℝ)..v, density d (-1) x := by
  let d := i.val+4
  have dl : 4 ≤ d := by dsimp [d]; omega
  have dh : d ≤ 9 := by dsimp [d]; omega
  let x : ℝ := (endpointGrid i).1/1000000
  let v : ℝ := (endpointGrid i).2/1000000
  let e : ℝ := 1/1000000
  obtain ⟨l,r,l',r',strict,xp,vp⟩ := endpoint_check i
  have inc (q : ℝ) : q ≤ q+e := by dsimp [e]; linarith
  have cont (s : ℝ) : Continuous (rootHeight d s) := by unfold rootHeight; fun_prop
  obtain ⟨u, uloc, ru⟩ := intermediate_value_Icc (inc x) (cont 1).continuousOn ⟨l.le,r.le⟩
  obtain ⟨w, wloc, rw'⟩ := intermediate_value_Icc (inc v) (cont (-1)).continuousOn ⟨l'.le,r'.le⟩
  have eval {s : ℝ} (unit : s=1 ∨ s= -1) (a b : ℝ) :
      (∫ y in a..b, density d s y) = primitive d s b-primitive d s a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv_small dl dh unit t)
      (by apply Continuous.intervalIntegrable; unfold density rootHeight K; fun_prop)
  have mono {s : ℝ} (unit : s=1 ∨ s= -1) : MonotoneOn (primitive d s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (primitive_deriv_small dl dh unit t).continuousAt.continuousWithinAt)
      (fun t _ => (primitive_deriv_small dl dh unit t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(primitive_deriv_small dl dh unit t).deriv]
    have tp : 0 ≤ t := interior_subset ht
    unfold density; positivity
  refine ⟨u,w,xp.trans_le uloc.1,vp.trans_le wloc.1,ru,rw',?_⟩
  rw [eval (.inl rfl),eval (.inr rfl)]
  have ua := mono (.inl rfl) (xp.le.trans uloc.1) (xp.le.trans (inc x)) uloc.2
  have wa := mono (.inr rfl) (zero_le_one.trans vp.le) ((zero_le_one.trans vp.le).trans wloc.1) wloc.1
  exact lt_of_le_of_lt (sub_le_sub_right ua _) (lt_of_lt_of_le strict (sub_le_sub_right wa _))

/-- The limiting endpoint comparison for every even m = 2d ≥ 8,
including the six finite degrees in Lemma 4.2. -/
theorem retained_endpoint {d : ℕ} (hd : 4 ≤ d) :
    ∃ u v : ℝ, 0 < u ∧ 1 < v ∧ rootHeight d 1 u = criticalHeight d ∧
      rootHeight d (-1) v = criticalHeight d ∧
      (∫ x in (0:ℝ)..u, (deriv (model (2*d) 2) x)^2/x) <
        ∫ x in (1:ℝ)..v, (deriv (model (2*d) (-2)) x)^2/x := by
  have existsRootsAndAction : ∃ u v : ℝ, 0 < u ∧ 1 < v ∧ rootHeight d 1 u = criticalHeight d ∧
      rootHeight d (-1) v = criticalHeight d ∧
      (∫ x in (0:ℝ)..u, density d 1 x) < ∫ x in (1:ℝ)..v, density d (-1) x := by
    by_cases large : 10 ≤ d
    · have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
      have tpos : 0 < criticalHeight d := by unfold criticalHeight; positivity
      have tsmall : criticalHeight d < 1 := by
        unfold criticalHeight
        apply (div_lt_one (by positivity)).mpr
        linarith [(critical_power_bounds large).2]
      have cont (s : ℝ) : Continuous (rootHeight d s) := by unfold rootHeight; fun_prop
      obtain ⟨u,ul,ur⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (cont 1).continuousOn
        (show criticalHeight d ∈ Icc (rootHeight d 1 0) (rootHeight d 1 1) by
          simp only [rootHeight,zero_pow (by omega : d ≠ 0), zero_mul,one_pow,one_mul]
          exact ⟨tpos.le,by linarith⟩)
      obtain ⟨v,vl,vr⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) (cont (-1)).continuousOn
        (show criticalHeight d ∈ Icc (rootHeight d (-1) 1) (rootHeight d (-1) 2) by
          norm_num [rootHeight]
          exact ⟨tpos.le,tsmall.le.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2))⟩)
      have up : 0 < u := ul.1.lt_of_ne (by rintro rfl; simp [rootHeight,zero_pow (by omega : d ≠ 0)] at ur; linarith)
      have vp : 1 < v := vl.1.lt_of_ne (by rintro rfl; norm_num [rootHeight] at vr; linarith)
      exact ⟨u,v,up,vp,ur,vr,retained_action_large large up vp ur vr⟩
    · let i : Fin 6 := ⟨d-4, by omega⟩
      have eq : i.val+4=d := by dsimp [i]; omega
      simpa only [eq] using retained_small i
  obtain ⟨u,v,up,vp,pr,mr,ineq⟩ := existsRootsAndAction
  refine ⟨u,v,up,vp,pr,mr,?_⟩
  have p := density_eq_squared_slope (d := d) (by omega) (s := 1) (.inl rfl)
  have m := density_eq_squared_slope (d := d) (by omega) (s := -1) (.inr rfl)
  simpa only [p,m, mul_one,mul_neg_one] using ineq

end ClassicalLienard.Well
