module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestRatio
public import ClassicalLienard.MovingCrest

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial SparseLienard
open scoped Topology

def potentialFall (q : ℝ[X]) (u : ℝ) :=
  -q.derivative.eval (potentialRadius u)/potentialRadius u

theorem potentialProfile_deriv (q : ℝ[X]) {u : ℝ} (up : 0<u) :
    HasDerivAt (fun v => q.eval (potentialRadius v)) (-potentialFall q u) u := by
  convert! (q.hasDerivAt _).comp u (potentialRadius_deriv up) using 1
  unfold potentialFall; ring

theorem potentialFall_deriv (q : ℝ[X]) {u : ℝ} (up : 0<u) :
    let r := potentialRadius u
    HasDerivAt (potentialFall q) (-(q.derivative.derivative.eval r)/r^2 + q.derivative.eval r/r^3) u := by
  have pos : 0<potentialRadius u := Real.sqrt_pos.mpr (by positivity)
  have dr := potentialRadius_deriv up
  have num := ((q.derivative.hasDerivAt _).comp u dr).neg
  convert! num.div dr pos.ne' using 1
  simp only [Pi.neg_apply,Function.comp_apply]
  field_simp; ring

/-- Descent on a fixed regular radial annulus only requires the ordinary
first and second derivatives of q there. Its linear coefficient is free. -/
theorem annular_control {q : ℝ[X]} {d l C B M V N : ℝ} (dp : 0<d) (dl : d≤l)
    (stop : potentialRadius B≤C) (nn : 0≤N) (mp : 0≤M) (vp : 0≤V)
    (bound : ∀ x∈Icc d C, |q.derivative.eval x|≤M)
    (curv : ∀ x∈Icc d C, |q.derivative.derivative.eval x|≤V)
    (fall : ∀ x∈Icc l C, N≤ -q.derivative.eval x) :
    let c := d^2/2
    DescentControl (fun x => q.eval (potentialRadius (c+x))) (fun x => potentialFall q (c+x))
      (l^2/2-c) (B-c) (M/d) (N/C) (V/d^2+M/d^3) := by
  intro c
  have cp : 0<c := div_pos (sq_pos_of_pos dp) (by norm_num)
  have ca : 0≤l^2/2-c := by dsimp only [c]; linarith only [pow_le_pow_left₀ dp.le dl 2]
  have radius (x : ℝ) (hx : x∈Icc 0 (B-c)) : potentialRadius (c+x)∈Icc d C := by
    have dval : d=potentialRadius c := (potentialRadius_sq_div_two dp.le).symm
    exact ⟨dval.trans_le (potentialRadius_mono (le_add_of_nonneg_right hx.1)),
      (potentialRadius_mono (by linarith only [hx.2] : c+x≤B)).trans stop⟩
  have lower (x : ℝ) (hx : x∈Ioo (l^2/2-c) (B-c)) : l≤potentialRadius (c+x) := by
    rw [← potentialRadius_sq_div_two (dp.le.trans dl)]
    apply potentialRadius_mono; linarith only [hx.1]
  have within (x : ℝ) (hx : x∈Ioo (l^2/2-c) (B-c)) : x∈Icc 0 (B-c) := ⟨ca.trans hx.1.le,hx.2.le⟩
  have deriv (x : ℝ) (hx : x∈Ioo (l^2/2-c) (B-c)) :
      HasDerivAt (fun v => potentialFall q (c+v))
        (-q.derivative.derivative.eval (potentialRadius (c+x))/(potentialRadius (c+x))^2+
          q.derivative.eval (potentialRadius (c+x))/(potentialRadius (c+x))^3) x := by
    have jet := potentialFall_deriv q (add_pos_of_pos_of_nonneg cp (within x hx).1)
    simpa only [Function.comp_def,mul_one] using jet.comp x ((hasDerivAt_id x).const_add c)
  have rc : Continuous (fun x : ℝ => potentialRadius (c+x)) :=
    potentialRadius_continuous.comp (continuous_const.add continuous_id)
  refine ⟨(q.continuous.comp rc).continuousOn,?_,?_,?_,?_,fun x hx => (deriv x hx).differentiableAt,?_⟩
  · intro x hx
    have jet := potentialProfile_deriv q (add_pos cp hx.1)
    simpa only [Function.comp_def,mul_one] using jet.comp x ((hasDerivAt_id x).const_add c)
  · intro x hx
    have loc := radius x hx
    rw [potentialFall,abs_div,abs_neg,abs_of_pos (dp.trans_le loc.1)]
    exact div_le_div₀ mp (bound _ loc) dp loc.1
  · intro x hx
    have loc := radius x (within x hx)
    exact div_le_div₀ (nn.trans (fall _ ⟨lower x hx,loc.2⟩)) (fall _ ⟨lower x hx,loc.2⟩) (dp.trans_le loc.1) loc.2
  · exact (q.derivative.continuous.comp rc).neg.continuousOn.div rc.continuousOn
      (fun x hx => (dp.trans_le (radius x ⟨ca.trans hx.1,hx.2⟩).1).ne')
  · intro x hx
    have loc := radius x (within x hx)
    have rp := dp.trans_le loc.1
    rw [(deriv x hx).deriv]
    apply (abs_add_le ..).trans
    simp only [abs_div,abs_neg,abs_of_pos (pow_pos rp _)]
    exact add_le_add (div_le_div₀ vp (curv _ loc) (sq_pos_of_pos dp) (pow_le_pow_left₀ dp.le loc.1 2))
      (div_le_div₀ mp (bound _ loc) (pow_pos dp 3) (pow_le_pow_left₀ dp.le loc.1 3))

end ClassicalLienard.Cap
