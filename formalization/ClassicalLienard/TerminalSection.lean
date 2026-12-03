import ClassicalLienard.Exterior

noncomputable section
namespace ClassicalLienard
open Set

/-- Convert a derivative bound on the same terminal map into a relative
gap estimate for any three of its actual section data. The intermediate
points for the two secants may differ. -/
theorem terminal_gap_distortion {K : ℝ → ℝ} {l r ε δ : ℝ}
    (smooth : ∀ x∈Icc l r, DifferentiableAt ℝ K x)
    (pos : ∀ x∈Icc l r, 0<deriv K x)
    (osc : ∀ x∈Icc l r, ∀ y∈Icc l r, |ε*Real.log (deriv K x)-ε*Real.log (deriv K y)|≤δ)
    {x y z : ℝ} (hx : x∈Icc l r) (hy : y∈Icc l r) (hz : z∈Icc l r) (xy : x≠y) (xz : x≠z) :
    |ε*Real.log (|K x-K y|/|K x-K z|)-ε*Real.log (|x-y|/|x-z|)| ≤ δ := by
  have ordered {a b : ℝ} (ha : a∈Icc l r) (hb : b∈Icc l r) (ab : a<b) :
      ∃ p∈Icc l r, |K b-K a|=deriv K p*|b-a| := by
    have sub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    have cont : ContinuousOn K (Icc a b) := fun u hu => (smooth u (sub hu)).continuousAt.continuousWithinAt
    obtain ⟨p,hp,eq⟩ := exists_hasDerivAt_eq_slope K (deriv K) ab cont
      (fun u hu => (smooth u (sub ⟨hu.1.le,hu.2.le⟩)).hasDerivAt)
    have pi := sub ⟨hp.1.le,hp.2.le⟩
    have d := (eq_div_iff (sub_pos.mpr ab).ne').mp eq
    refine ⟨p,pi,?_⟩
    rw [← d,abs_mul,abs_of_pos (pos p pi)]
  have secant {u v : ℝ} (hu : u∈Icc l r) (hv : v∈Icc l r) (une : u≠v) :
      ∃ p∈Icc l r, |K u-K v|=deriv K p*|u-v| := by
    rcases lt_or_gt_of_ne une with small|big
    · obtain ⟨p,hp,q⟩ := ordered hu hv small
      exact ⟨p,hp,by simpa only [abs_sub_comm (K v) (K u),abs_sub_comm v u] using q⟩
    · exact ordered hv hu big
  obtain ⟨p,hp,py⟩ := secant hx hy xy
  obtain ⟨q,hq,qz⟩ := secant hx hz xz
  have y0 := abs_pos.mpr (sub_ne_zero.mpr xy)
  have z0 := abs_pos.mpr (sub_ne_zero.mpr xz)
  have p0 := pos p hp
  have q0 := pos q hq
  rw [py,qz,Real.log_div (mul_pos p0 y0).ne' (mul_pos q0 z0).ne',Real.log_div y0.ne' z0.ne',
    Real.log_mul p0.ne' y0.ne',Real.log_mul q0.ne' z0.ne']
  convert! osc p hp q hq using 2
  ring

/-- A quantitative form of the last implication in Lemma 3.4. If the
pre-terminal growth costs at most D, a strict exponential margin leaves
an exponentially small error in the physical relative gap. -/
theorem terminal_exponential_margin {ε D A γ B C width error : ℝ} (ep : 0<ε) (bp : 0≤B) (cp : 0≤C)
    (small : width≤B*Real.exp (-A/ε)) (margin : γ≤A-D)
    (distortion : error≤C*(width*Real.exp (D/ε))) :
    error≤(C*B)*Real.exp (-γ/ε) := by
  have exporder : Real.exp ((-A+D)/ε)≤Real.exp (-γ/ε) :=
    Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right ep).mpr (by linarith))
  calc
    error ≤ C*((B*Real.exp (-A/ε))*Real.exp (D/ε)) :=
      distortion.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le) cp)
    _ = (C*B)*Real.exp ((-A+D)/ε) := by rw [add_div,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exporder (mul_nonneg cp bp)

end ClassicalLienard

