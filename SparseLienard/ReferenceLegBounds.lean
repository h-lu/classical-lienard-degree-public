module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UpperTurnGraph
public import SparseLienard.ScalarIntervalBounds

@[expose] public section

/-! At a fixed positive distance before a reference turn the outgoing
ordinate exceeds its profile by at least a constant times the restoring
strength. On the descending branch there is a matching upper bound. -/
noncomputable section
namespace SparseLienard.UpperTurnGraph
open Set
set_option maxHeartbeats 900000

def gap {φ ε B h} (G : UpperTurnGraph φ ε B h) (u : ℝ) := G.ordinate u-φ u

theorem gap_continuous {φ ε B h} (G : UpperTurnGraph φ ε B h) (fc : ContinuousOn φ (Icc 0 B)) :
    ContinuousOn G.gap (Icc 0 B) := G.continuous.sub fc

theorem gap_pos {φ ε B h} (G : UpperTurnGraph φ ε B h) {u} (hu : u∈Ico 0 B) :
    0<G.gap u := sub_pos.mpr (G.above u hu)

@[simp] theorem gap_turn {φ ε B h} (G : UpperTurnGraph φ ε B h) : G.gap B=0 := sub_eq_zero.mpr G.turn

theorem gap_deriv {φ ε B h} (G : UpperTurnGraph φ ε B h) {ν u : ℝ} (hu : u∈Ioo 0 B)
    (dφ : HasDerivAt φ (-ν) u) : HasDerivAt G.gap (ν-ε/G.gap u) u := by
  convert! (G.equation u hu).sub dφ using 1
  dsimp only [gap]; ring

theorem gap_upper {φ ε B h} (G : UpperTurnGraph φ ε B h) (ep : 0<ε)
    (fc : ContinuousOn φ (Icc 0 B)) {ν : ℝ → ℝ} {u N : ℝ}
    (loc : u∈Icc 0 B) (np : 0<N) (dφ : ∀ x∈Ioo u B, HasDerivAt φ (-ν x) x)
    (fall : ∀ x∈Ioo u B, N≤ν x) : G.gap u≤ε/N := by
  by_contra! above
  have sub := Icc_subset_Icc_left (b := B) loc.1
  have more := stays_above_of_growing ((G.gap_continuous fc).mono sub) above
    (f := G.gap) (v := fun x => ν x-ε/G.gap x)
    (fun x hx => G.gap_deriv ⟨loc.1.trans_lt hx.1,hx.2⟩ (dφ x hx)) (fun x hx large => by
      have pos := (div_pos ep np).trans large
      have bound : ε/G.gap x≤N := (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ np).mp large])
      exact sub_nonneg.mpr (bound.trans (fall x hx))) B (right_mem_Icc.mpr loc.2)
  rw [G.gap_turn] at more
  exact (div_pos ep np).not_gt more

theorem gap_lower {φ ε B h} (G : UpperTurnGraph φ ε B h) (ep : 0<ε)
    (fc : ContinuousOn φ (Icc 0 B)) {ν : ℝ → ℝ} {x c M : ℝ} (xp : 0≤x) (early : x<B)
    (dφ : ∀ u∈Ioo x B, HasDerivAt φ (-ν u) u) (bound : ∀ u∈Ioo x B, ν u≤M)
    (mp : 0≤M) (cp : 0<c) (slow : 2*M*c≤1) (room : c^2*ε≤B-x) : c*ε≤G.gap x := by
  by_contra! small
  have cont := (G.gap_continuous fc).mono (Icc_subset_Icc_left (b := B) xp)
  have interior {u} (hu : u∈Ioo x B) : u∈Ioo 0 B := ⟨xp.trans_lt hu.1,hu.2⟩
  have speed {u : ℝ} (hu : u∈Ioo x B) (short : G.gap u<c*ε) :
      2*ν u*G.gap u≤ε := by
    have pos := G.gap_pos ⟨(interior hu).1.le,hu.2⟩
    calc
      2*ν u*G.gap u ≤ 2*M*G.gap u := mul_le_mul_of_nonneg_right (by linarith only [bound u hu]) pos.le
      _ ≤ 2*M*(c*ε) := mul_le_mul_of_nonneg_left short.le (by positivity)
      _ ≤ ε := by linarith only [mul_le_mul_of_nonneg_right slow ep.le]
  have stays := stays_above_of_growing cont.neg (neg_lt_neg small)
    (v := fun u => -(ν u-ε/G.gap u)) (fun u hu => (G.gap_deriv (interior hu) (dφ u hu)).neg)
    (fun u hu neg => by
      have pos := G.gap_pos ⟨(interior hu).1.le,hu.2⟩
      have v := speed hu (neg_lt_neg_iff.mp neg)
      have d := (le_div_iff₀ pos).mpr (show ν u*G.gap u≤ε by linarith only [v,ep])
      linarith only [d])
  let energy := fun u => -(G.gap u^2+ε*u)
  have ec : ContinuousOn energy (Icc x B) := ((cont.pow 2).add (continuousOn_const.mul continuousOn_id)).neg
  have de (u : ℝ) (hu : u∈Ioo x B) : HasDerivAt energy (ε-2*ν u*G.gap u) u := by
    have pos := G.gap_pos (u := u) ⟨(interior hu).1.le,hu.2⟩
    have der := (((G.gap_deriv (interior hu) (dφ u hu)).pow 2).add ((hasDerivAt_id u).const_mul ε)).neg
    convert! der using 1
    field_simp [pos.ne']; ring
  have nn (u : ℝ) (hu : u∈Ioo x B) : 0≤ε-2*ν u*G.gap u :=
    sub_nonneg.mpr (speed hu (neg_lt_neg_iff.mp (stays u ⟨hu.1.le,hu.2.le⟩)))
  have inc := interval_increment_nonneg early.le ec de nn
  dsimp only [energy] at inc
  rw [G.gap_turn] at inc
  have less := sq_lt_sq' (show -(c*ε)<G.gap x from (neg_lt_zero.mpr (mul_pos cp ep)).trans (G.gap_pos ⟨xp,early⟩)) small
  nlinarith only [inc,less,mul_le_mul_of_nonneg_right room ep.le]

end SparseLienard.UpperTurnGraph
