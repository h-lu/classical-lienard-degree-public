module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DescendingCuts
public import SparseLienard.R48FoldJet

public section

/-! Uniform physical shooting on the descent of the literal terminal fold. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology

theorem crest_falls {d : ℕ} (hd : 1≤d) {c : ℝ} (cp : 0<c) : StrictAntiOn (crest d c) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold crest; fun_prop)
  rw [interior_Ici]
  intro x hx
  have xp : 1<x := hx
  have derivative := (((hasDerivAt_pow d x).sub ((hasDerivAt_pow (d+8) x).const_mul (d/(d+8:ℝ)))).const_mul c).deriv
  change deriv (fun y : ℝ => c*(y^d-d/(d+8:ℝ)*y^(d+8))) x<0
  simp only [Pi.sub_apply] at derivative
  rw [derivative]
  have e : d+7=(d-1)+8 := by omega
  have denom : (d:ℝ)+8≠0 := by positivity
  have factor : c*((d:ℝ)*x^(d-1)-d/(d+8:ℝ)*((↑(d+8:ℕ):ℝ)*x^(d+8-1)))=
      c*(d:ℝ)*x^(d-1)*(1-x^8) := by
    push_cast; rw [e,pow_add]; field_simp
  rw [factor]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos cp (by exact_mod_cast (show 0<d by omega)))
    (pow_pos (zero_lt_one.trans xp) _)) (sub_neg.mpr (one_lt_pow₀ xp (by decide)))

theorem crest_strict_max {d : ℕ} (hd : 1≤d) {c : ℝ} (cp : 0<c) {x : ℝ} (xp : 0≤x)
    (ne : x≠1) : crest d c x<crest d c 1 := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact crest_rises hd cp ⟨xp,lt.le⟩ ⟨zero_le_one,le_rfl⟩ lt
  · exact crest_falls hd cp (show (1:ℝ)∈Ici 1 from le_refl (1:ℝ)) (show x∈Ici 1 from gt.le) gt

theorem crest_descending_cuts {d : ℕ} (hd : 1≤d) {c H : ℝ} (cp : 0<c) (hp : 0<H) :
    Nonempty (DescendingCuts (crest d c) H) := by
  let a : ℝ := d/(d+8:ℝ)
  have ap : 0<a := div_pos (by exact_mod_cast (show 0<d by omega)) (by positivity)
  obtain ⟨C,one,big⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_pow_atTop (α := ℝ) (by decide : 8≠0)).eventually_gt_atTop ((1+H/c)/a))).exists
  have stop : crest d c C< -H := by
    have h := (div_lt_iff₀ ap).mp big
    have drop : 1-a*C^8< -(H/c) := by linarith only [h]
    calc crest d c C = c*C^d*(1-a*C^8) := by unfold crest a; rw [pow_add]; ring
         _ ≤ c*(1-a*C^8) := mul_le_mul_of_nonpos_right
            (le_mul_of_one_le_right cp.le (one_le_pow₀ one.le)) (by linarith only [drop,div_pos hp cp])
         _ < -H := by simpa only [mul_neg,mul_div_cancel₀ _ cp.ne'] using mul_lt_mul_of_pos_left drop cp
  have at0 : crest d c 0=0 := by simp [crest,zero_pow (show d≠0 by omega)]
  have rise := crest_rises hd cp
  exact descending_cuts_of_descent hp (by unfold crest; fun_prop)
    (fun x hx => at0 ▸ rise.monotoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1)
    (at0 ▸ rise ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one) one stop
    ((crest_falls hd cp).antitoneOn.mono (fun _ hx => hx.1))

theorem sqrt_foldEpsilon {d : ℕ} (hd : 1≤d) {R : ℝ} (rp : 0<R) :
    Real.sqrt (foldEpsilon d R)=1/R^(d-1) := by
  have eq : R^d=R^(d-1)*R := by rw [← pow_succ]; congr 1; omega
  rw [foldEpsilon,Real.sqrt_sq (div_pos rp (pow_pos rp d)).le,eq]
  field_simp

/-- The same cuts work on the whole three-coefficient box and both
sides, for every bounded physical turning ordinate. The reference
is shot from the fixed scaled lower hit -H. -/
theorem uniform_descending_marks_at {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A : ℝ)
    {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop,
      ∀ w∈controlBox lo hi M, ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ h : ℝ, |h|≤A →
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F ε σ H z,
        S.flight.path S.time 1=h/R^d ∧ D.buffer<turnRadius F ε σ S.reference ∧
        turnRadius F ε σ S.reference≤D.cut ∧ D.gap<turnPotential F ε σ S.reference-turnPotential F ε σ S.upper := by
  obtain ⟨η,ep,all⟩ := D.realize hp
  have slow : Tendsto (fun R : ℝ => D.buffer/R^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have small : Tendsto (fun R : ℝ => A/R^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [normalized_uniform degree md ed lo hi M D.cut ep,slow.eventually_lt_const ep,
    small.eventually_lt_const ep,eventually_gt_atTop (0:ℝ)] with R close speed level rp
  intro w hw σ side h hh
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  apply all (normalized_double_zero dvd (by omega) mm R w) (sq_pos_of_pos (div_pos rp (pow_pos rp _))) unit
  · rw [abs_div,abs_of_pos (pow_pos rp d)]
    exact (div_le_div_of_nonneg_right hh (pow_pos rp d).le).trans_lt level
  · change Real.sqrt (foldEpsilon d R)*D.buffer<η
    rw [sqrt_foldEpsilon (by omega) rp]; simpa only [one_div,div_eq_inv_mul,mul_one] using speed
  · exact close w hw σ side

end SparseLienard.R48Fold
