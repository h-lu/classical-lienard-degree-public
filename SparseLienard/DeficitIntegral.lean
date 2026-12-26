module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TurnResponse

public section

/-! Integrate the genuine inward variational response over a finite
interval of turning potentials. All exponents below are evaluated on
the physical polynomial flow. -/

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target Polynomial
open scoped Topology

/-- Exact finite counterpart of the inward turn integral in R48. -/
theorem squared_deficit_integral {P : ℝ[X]} {ε σ p q : ℝ} (he : 0 < ε)
    (nz : σ ≠ 0) (zero : P.eval 0=0) (pq : p < q)
    (flights : ∀ x ∈ Icc p q, Nonempty (HalfFlight (field P ε) σ x (lowerHit (field P ε) σ x))) :
    let F := turnPotential P ε σ
    let b := lowerHit (field P ε) σ
    F p < F q ∧ ∃ J : ℝ → ℝ, ContinuousOn J (Icc (F p) (F q)) ∧
      (∀ u ∈ Icc (F p) (F q), ∃ x ∈ Icc p q, ∃ H : HalfFlight (field P ε) σ x (b x),
        ∃ t ∈ Ioo 0 H.time, H.path t 1=P.eval (H.path t 0) ∧ (H.path t 0)^2/2=u ∧
          J u = ∫ s in t..H.time, σ*P.derivative.eval (H.path s 0)) ∧
      ((b q)^2-(b p)^2)/2 = ε*∫ u in F p..F q, Real.exp (-J u) := by
  let F := turnPotential P ε σ
  let b := lowerHit (field P ε) σ
  let Y := fun x => (b x)^2/2
  let I := Icc p q
  let gain := fun x => deriv Y x/(ε*deriv F x)
  have leaf (x : ℝ) (hx : x ∈ I) :
      ContDiffAt ℝ 1 F x ∧ ContDiffAt ℝ 1 Y x ∧ 0 < deriv F x ∧
      ∃ H : HalfFlight (field P ε) σ x (b x), ∃ t ∈ Ioo 0 H.time, H.path t 1=P.eval (H.path t 0) ∧
        (H.path t 0)^2/2=F x ∧ gain x = Real.exp (-(∫ s in t..H.time, σ*P.derivative.eval (H.path s 0))) := by
    let H := (flights x hx).some
    obtain ⟨t,ht,tr,_⟩ := H.unique_turn zero he
    have turn := sub_eq_zero.mp tr
    obtain ⟨smooth,dT⟩ := H.turn_germ he nz zero ht turn
    have reg := (actual_half_germ zero nz H).choose_spec.2.2.1
    let D := fun s => -σ*P.derivative.eval (H.path s 0)
    let A := ∫ s in (0:ℝ)..t,D s
    let B := ∫ s in t..H.time,D s
    have dc : ContinuousOn D (Icc 0 H.time) := continuousOn_const.mul (P.derivative.continuous.comp_continuousOn
      ((continuous_apply 0).comp_continuousOn H.solves.continuousOn))
    have split : (∫ s in (0:ℝ)..H.time,D s)=A+B := (intervalIntegral.integral_add_adjacent_intervals
      ((dc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((dc.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)).symm
    have dt : deriv F x = x/ε*Real.exp A := dT.deriv
    have dy := ((H.lower_derivative nz zero).pow 2).div_const 2
    have yval : deriv Y x = x*Real.exp (A+B) := by
      have by0 : b x ≠ 0 := H.lower_neg.ne
      change HasDerivAt Y (↑(2:ℕ)*b x^(2-1)*(x/b x*Real.exp (∫ s in (0:ℝ)..H.time,D s))/2) x at dy
      rw [dy.deriv,split]; norm_num; field_simp
    unfold gain
    refine ⟨smooth,(reg.pow 2).div_const 2,dt ▸ mul_pos (div_pos H.upper_pos he) (Real.exp_pos _),
      H,t,ht,turn,(H.turnPotential_eq he zero ht turn).symm,?_⟩
    have iB : B = -(∫ s in t..H.time, σ*P.derivative.eval (H.path s 0)) := by
      simp only [B,D,neg_mul,intervalIntegral.integral_neg]
    rw [yval,dt,Real.exp_add,← iB]
    field_simp [H.upper_pos.ne']
  have regF x (hx : x ∈ I) := (leaf x hx).1
  have regY x (hx : x ∈ I) := (leaf x hx).2.1
  have dpos x (hx : x ∈ I) := (leaf x hx).2.2.1
  have fc : ContinuousOn F I := fun x hx => (regF x hx).continuousAt.continuousWithinAt
  have dc : ContinuousOn (deriv F) I := fun x hx =>
    ((regF x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have dyc : ContinuousOn (deriv Y) I := fun x hx =>
    ((regY x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have strict : StrictMonoOn F I := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) fc (f' := deriv F)
    · intro x hx; exact ((regF x (interior_subset hx)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    · exact fun x hx => dpos x (interior_subset hx)
  obtain ⟨launch,lc,right,left⟩ := compact_coordinate_inverse pq fc strict
  let K := Icc (F p) (F q)
  let J := fun u => -Real.log (gain (launch u))
  have gain_pos x (hx : x ∈ I) : 0 < gain x := by
    obtain ⟨_,_,_,_,_,e⟩ := (leaf x hx).2.2.2
    exact e ▸ Real.exp_pos _
  have gc : ContinuousOn gain I := dyc.div (continuousOn_const.mul dc) (fun x hx => (mul_pos he (dpos x hx)).ne')
  have jc : ContinuousOn J K := ((gc.log (fun x hx => (gain_pos x hx).ne')).comp lc.continuousOn
    (fun u hu => (right u hu).1)).neg
  have image (x : ℝ) (hx : x ∈ I) : F x ∈ K := ⟨strict.monotoneOn (left_mem_Icc.mpr pq.le) hx hx.1,
    strict.monotoneOn hx (right_mem_Icc.mpr pq.le) hx.2⟩
  refine ⟨strict (left_mem_Icc.mpr pq.le) (right_mem_Icc.mpr pq.le) pq,J,jc,?_,?_⟩
  · intro u hu
    obtain ⟨hx,eq⟩ := right u hu
    obtain ⟨H,t,ht,tr,atF,val⟩ := (leaf _ hx).2.2.2
    exact ⟨_,hx,H,t,ht,tr,atF.trans eq,by simp [J,val]⟩
  · let f := fun u => ε*Real.exp (-J u)
    have fact (x : ℝ) (hx : x ∈ I) : f (F x)*deriv F x = deriv Y x := by
      simp only [f,J,left x hx,neg_neg,Real.exp_log (gain_pos x hx),gain]
      field_simp [(dpos x hx).ne']
    have yy := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := q) (f := Y)
      (fun x hx => ((regY x (by simpa only [uIcc_of_le pq.le] using hx)).differentiableAt (by simp)).hasDerivAt)
      (dyc.intervalIntegrable_of_Icc pq.le)
    have subst := intervalIntegral.integral_comp_mul_deriv' (a := p) (b := q) (f := F) (g := f)
      (fun x hx => ((regF x (by simpa only [uIcc_of_le pq.le] using hx)).differentiableAt (by simp)).hasDerivAt)
      (by simpa only [uIcc_of_le pq.le] using dc) (by
        rw [uIcc_of_le pq.le]
        apply (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn jc.neg)).mono
        exact image_subset_iff.mpr image)
    have congr := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := p) (b := q) (f := fun x => f (F x)*deriv F x)
      (g := deriv Y) (by rw [uIcc_of_le pq.le]; exact fact)
    change ((b q)^2-(b p)^2)/2 = _
    rw [sub_div,← show Y q-Y p = (b q)^2/2-(b p)^2/2 from rfl,← yy,← congr]
    simpa only [f,Function.comp_apply,intervalIntegral.integral_const_mul] using subst

end SparseLienard
