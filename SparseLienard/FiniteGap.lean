module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PotentialProfile

@[expose] public section

/-! Exact transport between two finite physical half-flights of one
profile. The coefficient is a divided difference evaluated on both arcs. -/

noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target
open scoped Topology

theorem linear_transport {w a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (wc : ContinuousOn w (Icc 0 T))
    (ac : ContinuousOn a (Icc 0 T)) (ode : ∀ t ∈ Ioo 0 T, HasDerivAt w (a t*w t) t) :
    w T = w 0*Real.exp (∫ t in (0:ℝ)..T, a t) := by
  let clip := fun t => max 0 (min T t)
  have cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have mem (t : ℝ) : clip t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have fixed t (ht : t ∈ Icc 0 T) : clip t = t := by simp [clip,min_eq_right ht.2,max_eq_right ht.1]
  let B := fun u => ∫ t in (0:ℝ)..u, a (clip t)
  have dB (t : ℝ) : HasDerivAt B (a (clip t)) t :=
    ((ac.comp_continuous cc mem).integral_hasStrictDerivAt 0 t).hasDerivAt
  have bc : Continuous B := continuous_iff_continuousAt.mpr fun t => (dB t).continuousAt
  let f := fun t => w t*Real.exp (-B t)
  have fc : ContinuousOn f (Icc 0 T) := wc.mul (Real.continuous_exp.comp bc.neg).continuousOn
  have fd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f 0 t := by
    convert! (ode t ht).mul ((dB t).neg.exp) using 1
    rw [fixed t ⟨ht.1.le,ht.2.le⟩]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT fc fd (intervalIntegrable_const)
  have val : f T = f 0 := sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using eq.symm)
  have zz : B 0 = 0 := by simp [B]
  have last : B T = ∫ t in (0:ℝ)..T, a t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]; exact fun t ht => congrArg a (fixed t ht)
  have mul := congrArg (fun v : ℝ => v*Real.exp (B T)) val
  simpa only [f,zz,neg_zero,Real.exp_zero,mul_one,mul_assoc,← Real.exp_add,neg_add_cancel,
    last] using mul

def PotentialGraph.u {q : ℝ → ℝ} {ε h b : ℝ} (G : PotentialGraph q ε h b) (s : ℝ) := (G.radius s)^2/2

/-- At common ordinate h−s, a change of upper launch from h to k
transports the difference of the two actual potentials exponentially. -/
theorem PotentialGraph.transport {q φ g : ℝ → ℝ} {ε h k b c T : ℝ}
    (G : PotentialGraph q ε h b) (H : PotentialGraph q ε k c) (hk : h < k) (zero : 0 ≤ T)
    (h₁ : T ≤ h-b) (h₂ : T ≤ h-c) (gc : Continuous g) (dg : ∀ x, HasDerivAt φ (g x) x)
    (agrees : ∀ r : ℝ, 0 ≤ r → φ (r^2/2) = q r) :
    let v := fun s => H.u (k-h+s)
    v T-G.u T = v 0*Real.exp (∫ s in (0:ℝ)..T, -meanDerivative g (v s) (G.u s)/ε) := by
  let v := fun s => H.u (k-h+s)
  let w := fun s => v s-G.u s
  let a := fun s => -meanDerivative g (v s) (G.u s)/ε
  have map (s : ℝ) (hs : s ∈ Icc 0 T) : k-h+s ∈ Icc 0 (k-c) :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hc : ContinuousOn v (Icc 0 T) :=
    ((H.continuous.pow 2).div_const 2).comp (continuousOn_const.add continuousOn_id) map
  have cc : ContinuousOn G.u (Icc 0 T) := ((G.continuous.pow 2).div_const 2).mono (Icc_subset_Icc_right h₁)
  have ac : ContinuousOn a (Icc 0 T) :=
    ((continuous_meanDerivative gc).comp_continuousOn (hc.prodMk cc)).neg.div_const ε
  have wd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt w (a s*w s) s := by
    have gmem : s ∈ Ioo 0 (h-b) := ⟨hs.1,hs.2.trans_le h₁⟩
    have hmem : k-h+s ∈ Ioo 0 (k-c) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hd := (H.equation _ hmem).comp s ((hasDerivAt_id s).const_add (k-h))
    have dif := meanDerivative_mul_sub gc dg (v s) (G.u s)
    rw [show φ (v s) = q (H.radius (k-h+s)) from agrees _ (H.positive _ hmem).le,
      show φ (G.u s) = q (G.radius s) from agrees _ (G.positive _ gmem).le] at dif
    convert! hd.sub (G.equation s gmem) using 1
    change -meanDerivative g (v s) (G.u s)/ε*(v s-G.u s) = _
    linear_combination (norm := ring) -1/ε*dif
  have val := linear_transport (w := w) zero (hc.sub cc) ac wd
  simpa only [w,a,v,PotentialGraph.u,G.start,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] using val

/-- Increasing the positive launch gives a strictly lower physical hit
on either side. Only existence of these two half-flights is required. -/
theorem HalfFlight.lower_lt_of_launch {P : ℝ[X]} {ε σ h k b c : ℝ}
    (G : HalfFlight (field P ε) σ h b) (H : HalfFlight (field P ε) σ k c)
    (he : 0 < ε) (unit : σ*σ=1) (divisible : X^2 ∣ P) (hk : h < k) : c < b := by
  obtain ⟨A,_⟩ := G.potential he unit
  obtain ⟨B,_⟩ := H.potential he unit
  obtain ⟨φ,g,gc,dg,agrees,_⟩ := exists_potential_profile divisible σ
  by_contra! bad
  have len : 0 ≤ h-c := sub_nonneg.mpr (H.lower_neg.trans G.upper_pos).le
  have eq := A.transport B hk len (sub_le_sub_left bad _) le_rfl gc dg agrees
  have val : 0 < B.u (k-h+0) := by
    have p := B.positive (k-h+0) ⟨by linarith,by linarith [G.upper_pos,H.lower_neg]⟩
    unfold PotentialGraph.u; positivity
  have same : k-h+(h-c) = k-c := by ring
  simp only [same,PotentialGraph.u,B.finish,zero_pow (by decide : 2 ≠ 0),zero_div] at eq
  exact (show ¬ 0 < 0-(A.radius (h-c))^2/2 by nlinarith [sq_nonneg (A.radius (h-c))])
    (eq.trans_gt (mul_pos val (Real.exp_pos _)))

end SparseLienard
