module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteGap

@[expose] public section

/-! The inward equation on a radial interval below the turn, and the
exact contraction between two inward graphs of the same profile. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- An inward radial solution stays strictly below its profile. Endpoints
may be included; differentiability is required on the interior. -/
structure InwardGraphOn (q : ℝ → ℝ) (ε : ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop where
  continuous : ContinuousOn y I
  below : ∀ x ∈ I, y x < q x
  equation : ∀ x ∈ interior I, HasDerivAt y (ε*x/(q x-y x)) x

theorem InwardGraphOn.mono {q y : ℝ → ℝ} {ε : ℝ} {I J : Set ℝ}
    (G : InwardGraphOn q ε I y) (sub : J ⊆ I) : InwardGraphOn q ε J y where
  continuous := G.continuous.mono sub
  below x hx := G.below x (sub hx)
  equation x hx := G.equation x (interior_mono sub hx)

/-- Inverting the strictly decreasing radius of an actual physical flight
gives the inward equation down to its actual lower hit, on any closed cut
strictly before the turning radius. -/
theorem HalfFlight.inward_graph {P : ℝ[X]} {ε σ h b T R : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (tm : T ∈ Ioo 0 H.time)
    (turn : H.path T 1=P.eval (H.path T 0)) (before : R<σ*H.path T 0) :
    ∃ y : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) y ∧ y 0=b ∧
      ∀ t ∈ Icc T H.time, σ*H.path t 0 ≤ R → y (σ*H.path t 0)=H.path t 1 := by
  let r := fun t => σ*H.path t 0
  let J := Icc T H.time
  have sub : J ⊆ Icc 0 H.time := Icc_subset_Icc_left tm.1.le
  have rc : ContinuousOn r J := continuousOn_const.mul ((continuous_apply 0).comp_continuousOn
    (H.solves.continuousOn.mono sub))
  have yc := (continuous_apply 1).comp_continuousOn (H.solves.continuousOn.mono sub)
  have stop : r H.time=0 := by simp [r,H.finish]
  obtain ⟨t0,_,_,sgn⟩ := H.unique_turn zero he
  obtain rfl := ((sgn T ⟨tm.1.le,tm.2.le⟩).2.2).mp (sub_eq_zero.mpr turn)
  have neg (t : ℝ) (ht : t ∈ Ioc T H.time) : H.path t 1-P.eval (H.path t 0)<0 :=
    ((sgn t ⟨tm.1.le.trans ht.1.le,ht.2⟩).2.1).mpr ht.1
  have strict : StrictMonoOn (fun t => -r t) J := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) rc.neg
      (f' := fun t => -(H.path t 1-P.eval (H.path t 0)))
    · intro t ht; rw [interior_Icc] at ht
      exact (H.radial_velocity unit ⟨tm.1.trans ht.1,ht.2⟩).neg.hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact neg_pos.mpr (neg t ⟨ht.1,ht.2.le⟩)
  obtain ⟨g,gc,inv,left⟩ := compact_coordinate_inverse tm.2 rc.neg strict
  let k := fun x => g (-x)
  have kc : Continuous k := gc.comp continuous_neg
  have atRadius {x : ℝ} (hx : x ∈ Icc 0 R) : k x ∈ J ∧ r (k x)=x := by
    have span : -x ∈ Icc (-r T) (-r H.time) := ⟨neg_le_neg (hx.2.trans before.le),by rw [stop]; linarith [hx.1]⟩
    obtain ⟨tj,id⟩ := inv (-x) span
    exact ⟨tj,neg_inj.mp id⟩
  have past {x : ℝ} (hx : x ∈ Icc 0 R) : T<k x := by
    have ⟨tj,eq⟩ := atRadius hx
    exact tj.1.lt_of_ne (fun same => (hx.2.trans_lt before).ne (by rw [← same] at eq; exact eq.symm))
  have xval {x : ℝ} (hx : x ∈ Icc 0 R) : σ*x=H.path (k x) 0 := by
    calc
      σ*x = σ*r (k x) := congrArg (σ*·) (atRadius hx).2.symm
      _ = _ := by simp only [r,← mul_assoc,unit,one_mul]
  let y := fun x => H.path (k x) 1
  refine ⟨y,⟨yc.comp kc.continuousOn (fun _ hx => (atRadius hx).1),?_,?_⟩,?_,?_⟩
  · intro x hx
    rw [xval hx]; exact sub_neg.mp (neg _ ⟨past hx,(atRadius hx).1.2⟩)
  · intro x hx
    rw [interior_Icc] at hx
    have hc : x ∈ Icc 0 R := ⟨hx.1.le,hx.2.le⟩
    obtain ⟨tj,id⟩ := atRadius hc
    have inside : k x ∈ Ioo 0 H.time := ⟨tm.1.trans (past hc),
      tj.2.lt_of_ne (fun e => hx.1.ne (by rwa [e,stop] at id))⟩
    have nz := (neg (k x) ⟨past hc,tj.2⟩).ne
    have dk := HasDerivAt.of_local_left_inverse kc.continuousAt (H.radial_velocity unit inside) nz
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) (fun v hv => (atRadius hv).2))
    have dy := hasDerivAt_pi.mp ((H.solves (k x) ⟨inside.1.le,inside.2.le⟩).hasDerivAt
      (Icc_mem_nhds inside.1 inside.2)) 1
    convert! dy.comp x dk using 1
    rw [xval hc]
    dsimp only [y]; simp only [Pi.smul_apply,smul_eq_mul,field_y]
    change σ*H.path (k x) 0=x at id
    nth_rw 1 [← id]
    rw [div_eq_mul_inv,show P.eval (H.path (k x) 0)-H.path (k x) 1 =
      -(H.path (k x) 1-P.eval (H.path (k x) 0)) by ring,inv_neg]; ring
  · have id := left H.time (right_mem_Icc.mpr tm.2.le)
    change g (-r H.time)=H.time at id
    simp only [stop,neg_zero] at id
    simp [y,k,id,H.finish]
  · intro t ht _
    change H.path (g (-(r t))) 1=H.path t 1
    exact congrArg (fun u => H.path u 1) (left t ht)

/-- Exact finite difference of two inward radial solutions, transported
from the smaller to the larger cut. -/
theorem InwardGraphOn.transport {q y z : ℝ → ℝ} {ε a b : ℝ} (ab : a≤b)
    (qc : ContinuousOn q (Icc a b)) (Y : InwardGraphOn q ε (Icc a b) y)
    (Z : InwardGraphOn q ε (Icc a b) z) :
    y b-z b=(y a-z a)*Real.exp (∫ x in a..b, ε*x/((q x-y x)*(q x-z x))) := by
  let A := fun x => ε*x/((q x-y x)*(q x-z x))
  have ac : ContinuousOn A (Icc a b) := (continuousOn_const.mul continuousOn_id).div
    ((qc.sub Y.continuous).mul (qc.sub Z.continuous)) (fun x hx => mul_ne_zero
      (sub_ne_zero.mpr (Y.below x hx).ne') (sub_ne_zero.mpr (Z.below x hx).ne'))
  let shift := fun t : ℝ => a+t
  have sc : Continuous shift := continuous_const.add continuous_id
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) (b-a)) : shift t ∈ Icc a b := by
    dsimp [shift]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have e := linear_transport (w := fun t => y (shift t)-z (shift t)) (a := fun t => A (shift t)) (sub_nonneg.mpr ab) (((Y.continuous.sub Z.continuous).comp sc.continuousOn mem))
    (ac.comp sc.continuousOn mem) (by
      intro t ht
      have inside : shift t ∈ interior (Icc a b) := by
        rw [interior_Icc]; dsimp [shift]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have ds : HasDerivAt shift 1 t := (hasDerivAt_id t).const_add a
      convert! ((Y.equation _ inside).sub (Z.equation _ inside)).comp t ds using 1
      simp only [A,mul_one]
      field_simp [(sub_pos.mpr (Y.below _ (interior_subset inside))).ne',
        (sub_pos.mpr (Z.below _ (interior_subset inside))).ne']; ring)
  change y (a+(b-a))-z (a+(b-a))=(y (a+0)-z (a+0))*Real.exp (∫ t in (0:ℝ)..(b-a), A (a+t)) at e
  rw [intervalIntegral.integral_comp_add_left A a] at e
  simpa only [add_zero,add_sub_cancel] using e

/-- With nonnegative restoring coefficient, moving inward contracts
absolute errors in the terminal ordinate. -/
theorem InwardGraphOn.contract {q y z : ℝ → ℝ} {ε a b : ℝ} (he : 0≤ε) (ha : 0≤a) (ab : a≤b)
    (qc : ContinuousOn q (Icc a b)) (Y : InwardGraphOn q ε (Icc a b) y)
    (Z : InwardGraphOn q ε (Icc a b) z) : |y a-z a| ≤ |y b-z b| := by
  rw [Y.transport ab qc Z,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_mul_of_one_le_right (abs_nonneg _)
  apply Real.one_le_exp_iff.mpr
  apply intervalIntegral.integral_nonneg ab
  intro x hx
  exact div_nonneg (mul_nonneg he (ha.trans hx.1)) (mul_nonneg
    (sub_nonneg.mpr (Y.below x hx).le) (sub_nonneg.mpr (Z.below x hx).le))

/-- Two global inward solutions with the same prescribed finite height
at infinity coincide on the whole radial half-line. -/
theorem inward_unique_at_infinity {q y z : ℝ → ℝ} {ε h : ℝ} (he : 0≤ε)
    (qc : ContinuousOn q (Ici 0)) (Y : InwardGraphOn q ε (Ici 0) y)
    (Z : InwardGraphOn q ε (Ici 0) z) (ly : Tendsto y atTop (𝓝 h))
    (lz : Tendsto z atTop (𝓝 h)) : EqOn y z (Ici 0) := by
  intro a ha
  have vanish : Tendsto (fun x => |y x-z x|) atTop (𝓝 0) := by simpa using (ly.sub lz).abs
  have bound : ∀ᶠ b in atTop, |y a-z a| ≤ |y b-z b| := by
    filter_upwards [eventually_ge_atTop a] with b hb
    have sub : Icc a b ⊆ Ici 0 := fun x hx => ha.trans hx.1
    exact (Y.mono sub).contract he ha hb (qc.mono sub) (Z.mono sub)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds vanish bound)
    (abs_nonneg _)))

end SparseLienard
