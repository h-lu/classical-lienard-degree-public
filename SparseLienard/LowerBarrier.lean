module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Turning
public import SparseLienard.Envelope

public section

/-! One-sided finite return estimates from an inward comparison function. -/

noncomputable section
namespace SparseLienard
open Set Hilbert16Target Polynomial

/-- A continuous function cannot enter the negative half-line if it is
nondecreasing on each open interval of negative values. -/
theorem nonneg_of_deriv_on_negative {f d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (fc : ContinuousOn f (Icc 0 T)) (init : 0 ≤ f 0)
    (fd : ∀ t ∈ Ioo 0 T, HasDerivAt f (d t) t)
    (up : ∀ t ∈ Ioo 0 T, f t < 0 → 0 ≤ d t) : 0 ≤ f T := by
  by_contra! neg
  let Z := Icc 0 T ∩ f ⁻¹' Ici 0
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (fc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s,⟨hs,fs⟩,last⟩ := compact.exists_isGreatest ⟨0,left_mem_Icc.mpr hT,init⟩
  have inc : MonotoneOn f (Icc s T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fc.mono (Icc_subset_Icc_left hs.1))
      (f' := d)
    · intro t ht; rw [interior_Icc] at ht
      exact (fd t ⟨hs.1.trans_lt ht.1,ht.2⟩).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact up _ ⟨hs.1.trans_lt ht.1,ht.2⟩ (lt_of_not_ge (fun pos =>
        (last ⟨⟨hs.1.trans ht.1.le,ht.2.le⟩,pos⟩).not_gt ht.1))
  exact neg.not_ge (fs.trans (inc (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2))

/-- Lower barrier evaluated in physical time. The integral of the
majorant slope controls the total loss after the ordinate drops below m−η. -/
theorem HalfFlight.lower_barrier {P : ℝ[X]} {ε σ h b R m η : ℝ}
    (H : HalfFlight (field P ε) σ h b) (unit : σ*σ=1) (hR : 0 ≤ R) (start : m-η ≤ h)
    (range : ∀ t ∈ Icc 0 H.time, σ*H.path t 0 ∈ Icc 0 R)
    {F dF : ℝ → ℝ} (dc : ∀ x ∈ Icc 0 R, HasDerivAt F (dF x) x)
    (inc : ∀ x ∈ Icc 0 R, 0 ≤ dF x)
    (majorize : ∀ x ∈ Icc 0 R, ε*x ≤ dF x*(P.eval (σ*x)-m+η)) :
    m-η-(F R-F 0) ≤ b := by
  let I := Icc 0 H.time
  let r := fun t => σ*H.path t 0
  let y := fun t => H.path t 1
  let w := fun t => y t-(m-η-(F R-F (r t)))
  have fmono : MonotoneOn F (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (dc x hx).continuousAt.continuousWithinAt) (f' := dF)
    · exact fun x hx => (dc x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => inc x (interior_subset hx)
  have fall (t : ℝ) (ht : t ∈ I) : F (r t) ≤ F R :=
    fmono (range t ht) (right_mem_Icc.mpr hR) (range t ht).2
  have zero : w 0 ≥ 0 := by
    have le := fall 0 (left_mem_Icc.mpr H.time_pos.le)
    change 0 ≤ y 0-(m-η-(F R-F (r 0)))
    have eq : y 0 = h := congrFun H.start 1
    linarith
  have rc : ContinuousOn r I := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have yc : ContinuousOn y I := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have fc : ContinuousOn F (Icc 0 R) := fun x hx => (dc x hx).continuousAt.continuousWithinAt
  have wc : ContinuousOn w I := yc.sub (continuousOn_const.sub (continuousOn_const.sub (fc.comp rc range)))
  let dw := fun t => -ε*r t-dF (r t)*(y t-P.eval (σ*r t))
  have derivW t (ht : t ∈ Ioo 0 H.time) : HasDerivAt w (dw t) t := by
    have tm : t ∈ I := ⟨ht.1.le,ht.2.le⟩
    have dx := H.radial_velocity unit ht
    have dy := hasDerivAt_pi.mp ((H.solves t tm).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) 1
    have v := (dc _ (range t tm)).comp t dx
    convert! dy.sub ((v.const_sub (F R)).const_sub (m-η)) using 1
    simp [dw,r,y,← mul_assoc,unit]; ring_nf; simp
  have finish := nonneg_of_deriv_on_negative H.time_pos.le wc zero derivW (by
    intro t ht neg
    have tm : t ∈ I := ⟨ht.1.le,ht.2.le⟩
    have fr := fall t tm
    change y t-(m-η-(F R-F (r t))) < 0 at neg
    have low : y t ≤ m-η := by linarith
    have bound := majorize _ (range t tm)
    dsimp [dw]
    nlinarith only [bound,mul_le_mul_of_nonneg_left low (inc _ (range t tm))])
  simpa [w,y,r,H.finish] using sub_nonneg.mp finish

theorem HalfFlight.radial_range_of_barrier {P : ℝ[X]} {ε σ h b R : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0 ≤ ε) (unit : σ*σ=1) (hR : 0 < R)
    (barrier : h < P.eval (σ*R)) :
    ∀ t ∈ Icc 0 H.time, σ*H.path t 0 ∈ Icc 0 R := by
  intro t ht
  constructor
  · rcases ht.1.eq_or_lt with eq|l
    · simp [← eq,H.start]
    rcases ht.2.eq_or_lt with eq|r
    · simp [eq,H.finish]
    exact (H.side t ⟨l,r⟩).le
  · exact le_of_not_gt (fun far => barrier.not_ge (passed_value_le_upper_hit H he unit hR ⟨t,ht,far⟩))

/-- Integrate a quadratic well and an integrable exterior majorant.
The free rational z is the square root of the comparison depth. -/
theorem HalfFlight.quadratic_tail_loss {P : ℝ[X]} {ε σ h b R m A ρ z : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0 ≤ ε) (unit : σ*σ=1) (hR : 0 < R)
    (radial : h < P.eval (σ*R)) (start : m ≤ h) (cut : 0 ≤ A) (depth : 0 < z)
    (near : ∀ x ∈ Icc 0 R, x ≤ A → (x-ρ)^2/4 ≤ P.eval (σ*x)-m)
    (far : ∀ x ∈ Icc 0 R, A ≤ x → x*(1+x)^2 ≤ P.eval (σ*x)-m) :
    m-b ≤ z^2 + ε*(2*A/z*Real.pi+1) := by
  let den := fun x => (x-ρ)^2/4+z^2
  let F := fun x => ε*((2*A/z)*Real.arctan ((x-ρ)/(2*z))-1/(1+x))
  let dF := fun x => ε*(A/den x+1/(1+x)^2)
  have dpos (x : ℝ) : 0 < den x := by dsimp [den]; positivity
  have derivF (x : ℝ) (hx : x ∈ Icc 0 R) : HasDerivAt F (dF x) x := by
    have nonzero : 1+x ≠ 0 := by linarith [hx.1]
    have ar := ((((hasDerivAt_id x).sub_const ρ).div_const (2*z)).arctan).const_mul (2*A/z)
    have recip := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_add 1) nonzero
    convert! ((ar.sub recip).const_mul ε) using 1
    dsimp [dF,den]
    have extra : 0 < (2*z)^2+(x-ρ)^2 := by positivity
    field_simp
    ring
  have major (x : ℝ) (hx : x ∈ Icc 0 R) : ε*x ≤ dF x*(P.eval (σ*x)-m+z^2) := by
    dsimp [dF]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he
    let v := P.eval (σ*x)-m+z^2
    have recip : 0 ≤ 1/(1+x)^2 := by positivity
    have ade : 0 ≤ A/den x := div_nonneg cut (dpos x).le
    rcases le_total x A with close|outer
    · have well : den x ≤ v := by dsimp [den,v]; linarith [near x hx close]
      have base : A/den x*den x = A := div_mul_cancel₀ _ (dpos x).ne'
      have extra := mul_nonneg recip ((dpos x).le.trans well)
      change x ≤ (A/den x+1/(1+x)^2)*v
      linarith only [close,base,mul_le_mul_of_nonneg_left well ade,extra]
    · have tail : x*(1+x)^2 ≤ v := (far x hx outer).trans (le_add_of_nonneg_right (sq_nonneg z))
      have pos : 0 < (1+x)^2 := by have := hx.1; positivity
      have bound : x ≤ v/(1+x)^2 := (le_div_iff₀ pos).mpr tail
      have extra := mul_nonneg ade ((mul_nonneg hx.1 pos.le).trans tail)
      change x ≤ (A/den x+1/(1+x)^2)*v
      rw [add_mul]
      exact bound.trans ((le_add_of_nonneg_left extra).trans_eq (by ring))
  have lower := H.lower_barrier unit hR.le (show m-z^2 ≤ h by linarith [sq_nonneg z])
    (H.radial_range_of_barrier he unit hR radial) derivF (fun x _ =>
      mul_nonneg he (add_nonneg (div_nonneg cut (dpos x).le) (by positivity))) major
  have angle : Real.arctan ((R-ρ)/(2*z))-Real.arctan ((0-ρ)/(2*z)) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((R-ρ)/(2*z)),Real.neg_pi_div_two_lt_arctan ((0-ρ)/(2*z))]
  have weight : 0 ≤ 2*A/z := by positivity
  have diff : F R-F 0 ≤ ε*(2*A/z*Real.pi+1) := by
    dsimp only [F]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ he
    have pos : 0 ≤ 1/(1+R) := by positivity
    norm_num only [add_zero,div_one]
    linarith only [mul_le_mul_of_nonneg_left angle weight,pos]
  linarith

end SparseLienard
