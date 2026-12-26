module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreEnvelope
import all ClassicalLienard.CoreCapture
import all ClassicalLienard.CoreEnvelope

public section

/-! The integration-by-parts argument of frozen SparseLienard.SuffixAction,
applied to the regular polynomial weight of a core with a linear tilt. -/

noncomputable section
namespace ClassicalLienard
open Set Polynomial MeasureTheory SparseLienard

/-- Direct error bound between the physical inward divergence and the
running-minimum action on the full radial range of an actual flight. -/
theorem inward_weight_error {P : ℝ[X]} (g : ℝ[X]) {ε σ h b T : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0 < ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (hT : T ∈ Ioo 0 H.time) (turn : H.path T 1=P.eval (H.path T 0)) :
    let R := σ*H.path T 0
    let q := fun x => P.eval (σ*x)
    |ε*(∫ t in T..H.time, (σ*H.path t 0)*g.eval (σ*H.path t 0))-inwardAction q g R| ≤
      Real.sqrt ε*R*(|g.eval 0|+∫ x in (0:ℝ)..R, |g.derivative.eval x|) := by
  let r := fun t => σ*H.path t 0
  let y := fun t => H.path t 1
  let R := r T
  let q := fun x => P.eval (σ*x)
  let ℓ := suffixMin q R
  let S := Icc T H.time
  let K := Icc 0 R
  let v := fun t => y t-q (r t)
  let err := Real.sqrt ε*R
  have Rpos : 0 < R := H.side T hT
  have epos : 0 ≤ err := mul_nonneg (Real.sqrt_nonneg _) Rpos.le
  have xt (t : ℝ) : σ*r t=H.path t 0 := by simp [r,← mul_assoc,unit]
  have val (t : ℝ) : q (r t)=P.eval (H.path t 0) := by simp [q,xt]
  have fin : r H.time=0 := by simp [r,H.finish]
  have low : y H.time=b := congrFun H.finish 1
  have high : y T=q R := turn.trans (val T).symm
  have sub : S ⊆ Icc 0 H.time := Icc_subset_Icc_left hT.1.le
  have rc : ContinuousOn r S := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn (H.solves.continuousOn.mono sub))
  have yc : ContinuousOn y S := (continuous_apply 1).comp_continuousOn (H.solves.continuousOn.mono sub)
  have pc : ContDiff ℝ 1 P.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)
  have qc : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  obtain ⟨k,lip⟩ := qc.contDiffOn.exists_lipschitzOnWith (s := K) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have lc : ContinuousOn ℓ K := (suffixMin_lipschitz lip).continuousOn
  have vc : ContinuousOn v S := yc.sub (qc.continuous.comp_continuousOn rc)
  have dr (t : ℝ) (ht : t ∈ Ioo T H.time) : HasDerivAt r (v t) t := by
    simpa only [v,y,val] using H.radial_velocity unit ⟨hT.1.trans ht.1,ht.2⟩
  obtain ⟨z,_,_,sign⟩ := H.unique_turn zero he
  have eq := ((sign T ⟨hT.1.le,hT.2.le⟩).2.2).mp (sub_eq_zero.mpr turn)
  subst z
  have falling (t : ℝ) (ht : t ∈ S) : v t ≤ 0 := by
    exact le_of_not_gt (fun positive => ht.1.not_gt ((sign t (sub ht)).1.mp (by simpa [v,y,val] using positive)))
  have down : AntitoneOn r S := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) rc (f' := v)
    · intro t ht; rw [interior_Icc] at ht; exact (dr t ht).hasDerivWithinAt
    · exact fun t ht => falling t (interior_subset ht)
  have reaches (t : ℝ) (ht : t ∈ S) : r t ∈ K := by
    have a := down ht (right_mem_Icc.mpr hT.2.le) ht.2
    rw [fin] at a
    exact ⟨a,down (left_mem_Icc.mpr hT.2.le) ht ht.1⟩
  have envelope (t : ℝ) (ht : t ∈ S) : |y t-ℓ (r t)| ≤ err := by
    obtain ⟨x,hx,least,_,bound⟩ := H.inward_suffix he unit zero hT turn ht
    obtain ⟨z,hz,ident,minimal⟩ := suffixMin_attained (reaches t ht).2 qc.continuous.continuousOn
    have level : q x=ℓ (r t) := (le_antisymm (least z hz) (minimal x hx)).trans ident
    change (q x-y t)^2 ≤ ε*(R^2-(r t)^2) at bound
    rw [level] at bound
    apply (sq_le_sq₀ (abs_nonneg _) epos).mp
    simp only [err,sq_abs,mul_pow,Real.sq_sqrt he.le]
    nlinarith only [bound,mul_nonneg he.le (sq_nonneg (r t))]
  have changeVar {f : ℝ → ℝ} (fc : ContinuousOn f K) :
      (∫ t in T..H.time, f (r t)*v t) = -(∫ x in (0:ℝ)..R, f x) := by
    have h := intervalIntegral.integral_comp_mul_deriv'' (f := r) (f' := v) (g := f)
      (a := T) (b := H.time) (by simpa only [uIcc_of_le hT.2.le] using rc)
      (fun t ht => (dr t (by simpa only [min_eq_left hT.2.le,max_eq_right hT.2.le] using ht)).hasDerivWithinAt)
      (by simpa only [uIcc_of_le hT.2.le] using vc)
      (by rw [uIcc_of_le hT.2.le]; exact fc.mono (image_subset_iff.mpr reaches))
    simpa only [Function.comp_apply,fin,intervalIntegral.integral_symm (a := R) (b := 0),neg_neg] using h
  let dg := fun t => g.derivative.eval (r t)*v t
  have dgc : ContinuousOn dg S := (g.derivative.continuous.comp_continuousOn rc).mul vc
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := T) (b := H.time)
    (u := y) (v := fun t => g.eval (r t)) (u' := fun t => -ε*r t) (v' := dg)
    (by rw [uIcc_of_le hT.2.le]; exact yc) (by rw [uIcc_of_le hT.2.le]; exact g.continuous.comp_continuousOn rc)
    (by
      intro t ht
      rw [min_eq_left hT.2.le,max_eq_right hT.2.le] at ht
      have inside : t ∈ Ioo 0 H.time := ⟨hT.1.trans ht.1,ht.2⟩
      have d := hasDerivAt_pi.mp ((H.solves t ⟨inside.1.le,inside.2.le⟩).hasDerivAt (Icc_mem_nhds inside.1 inside.2)) 1
      convert! d using 1; simp [r]; ring)
    (by intro t ht; rw [min_eq_left hT.2.le,max_eq_right hT.2.le] at ht; exact (g.hasDerivAt _).comp t (dr _ ht))
    ((continuousOn_const.mul rc).intervalIntegrable_of_Icc hT.2.le) (dgc.intervalIntegrable_of_Icc hT.2.le)
  have density (t : ℝ) : -ε*r t*g.eval (r t) = -ε*((σ*H.path t 0)*g.eval (σ*H.path t 0)) := by
    dsimp [r]; ring
  simp only [density,low,fin,high] at parts
  rw [intervalIntegral.integral_const_mul] at parts
  have lc' := lc.comp rc reaches
  have subInt := intervalIntegral.integral_sub (μ := volume) ((yc.mul dgc).intervalIntegrable_of_Icc hT.2.le)
    ((lc'.mul dgc).intervalIntegrable_of_Icc hT.2.le)
  let A := fun t => (y t-ℓ (r t))*dg t
  have subInt' : (∫ t in T..H.time, A t) =
      (∫ t in T..H.time, y t*dg t)-(∫ t in T..H.time, ℓ (r t)*dg t) := by
    simpa only [A,sub_mul,Pi.mul_apply,Function.comp_apply] using subInt
  have term := changeVar (lc.mul g.derivative.continuous.continuousOn)
  have correction : (∫ t in T..H.time, ℓ (r t)*dg t) = -(∫ x in (0:ℝ)..R, ℓ x*g.derivative.eval x) := by
    simpa only [dg,Pi.mul_apply,mul_assoc] using term
  let J := ∫ t in T..H.time, (σ*H.path t 0)*g.eval (σ*H.path t 0)
  have delta : ε*J-inwardAction q g R = (ℓ 0-b)*g.eval 0+(∫ t in T..H.time,A t) := by
    dsimp only [inwardAction]
    change ε*J-(q R*g.eval R-ℓ 0*g.eval 0-_) = _
    change _ = b*g.eval 0-q R*g.eval R-(-ε)*J at parts
    linarith only [parts,subInt',correction]
  let major := fun t => err*(|g.derivative.eval (r t)| *(-v t))
  have mc : ContinuousOn major S := continuousOn_const.mul
    ((g.derivative.continuous.comp_continuousOn rc).abs.mul vc.neg)
  have ai : ContinuousOn A S := (yc.sub lc').mul dgc
  have absBound : |∫ t in T..H.time,A t| ≤ ∫ t in T..H.time,major t := by
    apply (intervalIntegral.abs_integral_le_integral_abs hT.2.le).trans
    apply intervalIntegral.integral_mono_on hT.2.le (ai.abs.intervalIntegrable_of_Icc hT.2.le)
      (mc.intervalIntegrable_of_Icc hT.2.le)
    intro t ht
    simp only [A,dg,major,abs_mul,abs_of_nonpos (falling t ht)]
    exact mul_le_mul_of_nonneg_right (envelope t ht) (mul_nonneg (abs_nonneg _) (neg_nonneg.mpr (falling t ht)))
  have mass := changeVar (f := fun x => |g.derivative.eval x|) g.derivative.continuous.abs.continuousOn
  have intMajor : (∫ t in T..H.time,major t) = err*(∫ x in (0:ℝ)..R, |g.derivative.eval x|) := by
    simp only [major,mul_neg,intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,mass,neg_neg]
  have hb := envelope H.time (right_mem_Icc.mpr hT.2.le)
  rw [low,fin,abs_sub_comm] at hb
  change |ε*J-inwardAction q g R| ≤ _
  rw [delta,mul_add]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (absBound.trans_eq intMajor)



open private core_tilt_bound from ClassicalLienard.CoreCapture
open private suffixMin_compare from ClassicalLienard.CoreEnvelope

/-- Compare the action of a tilted polynomial to the untilted action
at the same physical turning radius, including both endpoints. -/
theorem tilted_inward_action (P g : ℝ[X]) {ρ a σ R : ℝ} (rp : 0≤ρ) (rot : a∈Icc (-1:ℝ) 0)
    (side : σ=1 ∨ σ= -1) (rn : 0≤R) :
    |inwardAction (fun x => (tilt P (a*ρ)).eval (σ*x)) g R-inwardAction (fun x => P.eval (σ*x)) g R|≤
      ρ*R*slopeVariation g R := by
  let q := fun x => P.eval (σ*x)
  let Q := fun x => (tilt P (a*ρ)).eval (σ*x)
  have sm (A : ℝ[X]) : ContDiff ℝ 1 (fun x => A.eval (σ*x)) :=
    (show ContDiff ℝ 1 A.eval by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) A 1).comp (contDiff_const.mul contDiff_id)
  have cont (A : ℝ[X]) : ContinuousOn (suffixMin (fun x => A.eval (σ*x)) R) (Icc 0 R) := by
    obtain ⟨K,lip⟩ := (sm A).contDiffOn.exists_lipschitzOnWith (s:=Icc 0 R) one_ne_zero (convex_Icc ..) isCompact_Icc
    exact (suffixMin_lipschitz lip).continuousOn
  have eq (f : ℝ → ℝ) : inwardWeightedAction (suffixMin f R) g R=inwardAction f g R := by
    simp [inwardWeightedAction,inwardAction,suffixMin]
  rw [← eq Q,← eq q]
  apply inwardWeightedAction_sub_le g rn (cont _) (cont _)
  intro x hx
  rw [abs_sub_comm]
  exact suffixMin_compare (sm _).continuous (sm _).continuous hx.2
    (fun u hu => (core_tilt_bound P rp rot side (hx.1.trans hu.1)).trans (mul_le_mul_of_nonneg_left hu.2 rp))

end ClassicalLienard
