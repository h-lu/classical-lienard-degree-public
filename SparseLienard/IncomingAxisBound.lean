module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingIntercept

public section

/-! A polynomial lower bound on the inward axis gap from the radial
equation itself. It is uniform in the terminal ordinate. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem InwardGraphOn.axis_square {q y : ℝ → ℝ} {ε R B : ℝ} (Y : InwardGraphOn q ε (Icc 0 R) y)
    (he : 0≤ε) (rp : 0≤R) (cap : ∀ x∈Icc 0 R, q x≤B) :
    ε*R^2/2≤(B-y 0)^2 := by
  let D := B-y 0
  have dn : 0≤D := sub_nonneg.mpr ((Y.below 0 (left_mem_Icc.mpr rp)).le.trans (cap 0 (left_mem_Icc.mpr rp)))
  have ord := Y.monotoneOn he le_rfl
  let F := fun x => D*y x-ε*x^2/2
  have mono : MonotoneOn F (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      ((continuousOn_const.mul Y.continuous).sub ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2))
      (f' := fun x => D*(ε*x/(q x-y x))-ε*x)
    · intro x hx
      have d := ((Y.equation x hx).const_mul D).sub ((((hasDerivAt_id x).pow 2).const_mul ε).div_const 2)
      convert! d.hasDerivWithinAt using 1; simp; ring
    · intro x hx
      have xI := interior_subset hx
      have low := ord (left_mem_Icc.mpr rp) xI xI.1
      have gap := sub_pos.mpr (Y.below x xI)
      have eq : D*(ε*x/(q x-y x))-ε*x=(ε*x)*(D-(q x-y x))/(q x-y x) := by field_simp
      rw [eq]; exact div_nonneg (mul_nonneg (mul_nonneg he xI.1) (by dsimp [D]; linarith [cap x xI])) gap.le
  have bound := mono (left_mem_Icc.mpr rp) (right_mem_Icc.mpr rp) rp
  have last := (Y.below R (right_mem_Icc.mpr rp)).le.trans (cap R (right_mem_Icc.mpr rp))
  dsimp [F] at bound
  nlinarith only [bound,mul_le_mul_of_nonneg_left last dn,show D=B-y 0 from rfl]

/-- The test radius sqrt(ε/(8M²)) is inside the common quadratic ceiling.
The resulting bound ε/(8M) works at every terminal height. -/
theorem IncomingGraph.axis_gap_of_quadratic {q y : ℝ → ℝ} {ε h M T : ℝ}
    (Y : IncomingGraph q ε h y) (he : 0<ε) (mp : 0 < M) (tp : 0≤T)
    (room : ε≤8*M^2*T^2) (ceiling : ∀ x∈Icc 0 T, q x≤M*x^2) :
    ε/(8*M)≤ -y 0 := by
  let R := Real.sqrt (ε/(8*M^2))
  have rp : 0≤R := Real.sqrt_nonneg _
  have sq : R^2=ε/(8*M^2) := Real.sq_sqrt (by positivity)
  have rt : R≤T := (Real.sqrt_le_iff).mpr ⟨tp,by rw [div_le_iff₀ (by positivity)]; linarith only [room]⟩
  have cap (x : ℝ) (hx : x∈Icc 0 R) : q x≤M*R^2 :=
    (ceiling x ⟨hx.1,hx.2.trans rt⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) mp.le)
  have energy := (Y.graph.mono Icc_subset_Ici_self).axis_square he.le rp cap
  have q0 := ceiling 0 ⟨le_rfl,tp⟩
  have neg : y 0<0 := (Y.graph.below 0 (show 0∈Ici (0:ℝ) from le_refl (0:ℝ))).trans_le (by simpa using q0)
  rw [sq] at energy
  let u := ε/(8*M)
  have up : 0<u := div_pos he (by positivity)
  have e1 : M*(ε/(8*M^2))=u := by dsimp [u]; field_simp
  have e2 : ε*(ε/(8*M^2))/2=(2*u)^2 := by dsimp [u]; field_simp; ring
  rw [e1,e2] at energy
  have le := (sq_le_sq₀ (by positivity : 0≤2*u) (by linarith : 0≤u-y 0)).mp energy
  change u≤ -y 0; linarith

theorem ordinaryLimit_axis_gap_of_quadratic {P : ℝ[X]} {σ ε c d K M T : ℝ}
    (divisible : X^2∣P) (he : 0<ε) (unit : σ*σ=1) (cp : 0<c) (deg : 2<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (mp : 0 < M) (tp : 0≤T)
    (room : ε≤8*M^2*T^2) (ceiling : ∀ x∈Icc 0 T, P.eval (σ*x)≤M*x^2) :
    ε/(8*M)≤ -ordinaryLimit P ε σ := by
  let F := polynomialIncomingFamily divisible he unit cp deg tail
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (F.intercept_atTop divisible he unit cp deg tail).neg
  exact .of_forall fun h => (F.solves h).axis_gap_of_quadratic he mp tp room ceiling

end SparseLienard
