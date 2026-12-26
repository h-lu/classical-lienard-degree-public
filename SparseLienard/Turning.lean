module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.HalfReturn

public section

noncomputable section
namespace SparseLienard
open Set Hilbert16Target

theorem HalfFlight.radial_velocity {P : Polynomial ℝ} {ε σ a b : ℝ}
    (H : HalfFlight (field P ε) σ a b) (unit : σ*σ = 1) {t : ℝ} (ht : t ∈ Ioo 0 H.time) :
    HasDerivAt (fun s => σ*H.path s 0) (H.path t 1 - P.eval (H.path t 0)) t := by
  have ode := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa [← mul_assoc,unit] using (hasDerivAt_pi.mp ode 0).const_mul σ

/-- The radial velocity on a physical half-flight changes sign exactly
once. An integrating factor makes it strictly decreasing after multiplication
by a positive function, independently of the shape of the primitive. -/
theorem HalfFlight.unique_turn {P : Polynomial ℝ} {ε σ a b : ℝ}
    (H : HalfFlight (field P ε) σ a b) (zero : P.eval 0 = 0)
    (restoring : 0 < ε) :
    let v := fun t => H.path t 1 - P.eval (H.path t 0)
    ∃ T ∈ Ioo 0 H.time, v T = 0 ∧ ∀ t ∈ Icc 0 H.time,
      (0 < v t ↔ t < T) ∧ (v t < 0 ↔ T < t) ∧ (v t = 0 ↔ t = T) := by
  let x := fun t => H.path t 0
  let y := fun t => H.path t 1
  let v := fun t => y t - P.eval (x t)
  let I := Icc 0 H.time
  have xc : ContinuousOn x I := (continuous_apply 0).comp_continuousOn H.solves.continuousOn
  have yc : ContinuousOn y I := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have vc : ContinuousOn v I := yc.sub (P.continuous.comp_continuousOn xc)
  have d t (ht : t ∈ Ioo 0 H.time) := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  let clock := fun t => max 0 (min H.time t)
  have cc : Continuous clock := continuous_const.max (continuous_const.min continuous_id)
  have clockMem t : clock t ∈ I := ⟨le_max_left _ _,max_le H.time_pos.le (min_le_left _ _)⟩
  have fixed t (ht : t ∈ I) : clock t = t := by simp [clock,min_eq_right ht.2,max_eq_right ht.1]
  let q := fun t => σ*P.derivative.eval (x (clock t))
  have qc : Continuous q := continuous_const.mul (P.derivative.continuous.comp
    (xc.comp_continuous cc clockMem))
  let w := fun t => Real.exp (∫ s in (0:ℝ)..t, q s)
  have dw t : HasDerivAt w (w t * q t) t := (qc.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have wc : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  let z := fun t => w t*v t
  have anti : StrictAntiOn z I := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (wc.continuousOn.mul vc)
      (f' := fun t => w t * (-(ε*(σ*x t))))
    · intro t ht
      rw [interior_Icc] at ht
      have dx : HasDerivAt x (σ*v t) t := by simpa [x,y,v] using (hasDerivAt_pi.mp (d t ht) 0)
      have dy : HasDerivAt y (σ*(-ε*x t)) t := by simpa [x,y] using (hasDerivAt_pi.mp (d t ht) 1)
      have dv := dy.sub ((P.hasDerivAt (x t)).comp t dx)
      convert! ((dw t).mul dv).hasDerivWithinAt using 1
      simp [q,fixed t ⟨ht.1.le,ht.2.le⟩,v]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (mul_pos restoring (H.side t ht)))
  have v0 : v 0 = a := by simp [v,x,y,H.start,zero]
  have vT : v H.time = b := by simp [v,x,y,H.finish,zero]
  obtain ⟨T,hT,hit⟩ := intermediate_value_Icc' H.time_pos.le vc
    (show (0:ℝ) ∈ Icc (v H.time) (v 0) by rw [vT,v0]; exact ⟨H.lower_neg.le,H.upper_pos.le⟩)
  have inside : T ∈ Ioo 0 H.time := ⟨hT.1.lt_of_ne (fun e => by
    rw [← e,v0] at hit; exact H.upper_pos.ne' hit),hT.2.lt_of_ne (fun e => by
    rw [e,vT] at hit; exact H.lower_neg.ne hit)⟩
  have zT : z T = 0 := by simp [z,hit]
  refine ⟨T,inside,hit,?_⟩
  intro t ht
  change (0 < v t ↔ _) ∧ (v t < 0 ↔ _) ∧ (v t = 0 ↔ _)
  rcases lt_trichotomy t T with lt|eq|gt
  · have s := anti ht hT lt
    rw [zT] at s
    have pos : 0 < v t := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp s
    simp [lt,pos,lt.asymm,pos.asymm,pos.ne',lt.ne]
  · subst t; simp [hit]
  · have s := anti hT ht gt
    rw [zT] at s
    have neg : v t < 0 := neg_of_mul_neg_right s (Real.exp_pos _).le
    simp [gt,neg,gt.asymm,neg.asymm,neg.ne,gt.ne']

end SparseLienard
