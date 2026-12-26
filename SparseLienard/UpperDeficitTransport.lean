module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ReferenceLegBounds

public section

/-! Common-reference transport of two outgoing physical ordinates.
The logarithmic error is bounded even at the earlier singular turn. -/
noncomputable section
namespace SparseLienard.UpperTurnGraph
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 700000

private theorem difference_eq {φ ε B T k h} (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h)
    (early : T<B) (fc : ContinuousOn φ (Icc 0 B)) {u : ℝ} (loc : u∈Ico 0 T) :
    A.ordinate u-D.ordinate u=(A.ordinate 0-D.ordinate 0)*
      Real.exp (∫ x in (0:ℝ)..u, ε/(A.gap x*D.gap x)) := by
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right loc.2.le
  have subB : Icc 0 u ⊆ Icc 0 B := Icc_subset_Icc_right (loc.2.trans early).le
  have posA (x : ℝ) (hx : x∈Icc 0 u) := A.gap_pos ⟨hx.1,hx.2.trans_lt (loc.2.trans early)⟩
  have posD (x : ℝ) (hx : x∈Icc 0 u) := D.gap_pos ⟨hx.1,hx.2.trans_lt loc.2⟩
  apply linear_transport (a := fun x => ε/(A.gap x*D.gap x)) (w := fun x => A.ordinate x-D.ordinate x) loc.1 ((A.continuous.mono subB).sub (D.continuous.mono sub))
    (continuousOn_const.div (((A.gap_continuous fc).mono subB).mul
      ((D.gap_continuous (fc.mono (Icc_subset_Icc_right early.le))).mono sub))
      (fun x hx => mul_ne_zero (posA x hx).ne' (posD x hx).ne'))
  intro x hx
  have hc : x∈Icc 0 u := ⟨hx.1.le,hx.2.le⟩
  convert! (A.equation x ⟨hx.1,(hx.2.trans loc.2).trans early⟩).sub (D.equation x ⟨hx.1,hx.2.trans loc.2⟩) using 1
  change _= -ε/A.gap x- -ε/D.gap x
  field_simp [(posA x hc).ne',(posD x hc).ne']
  unfold gap; ring

theorem later_above {φ ε B T k h} (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h)
    (early : T<B) (fc : ContinuousOn φ (Icc 0 B)) :
    ∀ u∈Icc 0 T, D.ordinate u<A.ordinate u := by
  let d := fun x => A.ordinate x-D.ordinate x
  have dc : ContinuousOn d (Icc 0 T) := (A.continuous.mono (Icc_subset_Icc_right early.le)).sub D.continuous
  have last : 0<d T := sub_pos.mpr (D.turn.trans_lt (A.above T ⟨D.positive.le,early⟩))
  have first : 0<d 0 := by
    by_contra! neg
    have closed := dc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
    have subset : Ico 0 T ⊆ Icc 0 T ∩ d ⁻¹' Iic 0 := by
      intro x hx
      refine ⟨⟨hx.1,hx.2.le⟩,?_⟩
      change d x≤0
      exact (difference_eq A D early fc hx).trans_le (mul_nonpos_of_nonpos_of_nonneg neg (Real.exp_pos _).le)
    have mem : T∈closure (Ico 0 T) := by rw [closure_Ico D.positive.ne]; exact right_mem_Icc.mpr D.positive.le
    exact last.not_ge ((closure_minimal subset closed mem).2)
  intro x hx
  apply sub_pos.mp
  rcases hx.2.eq_or_lt with rfl|lt
  · exact last
  · rw [difference_eq A D early fc ⟨hx.1,lt⟩]; exact mul_pos first (Real.exp_pos _)

/-- On a compact part of the reference leg the difference of log ordinates
after subtraction of the common primitive grows between zero and the
reference gap at the turn divided by its lower barrier. -/
theorem corrected_increment {φ ε B T k h} (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h)
    (ep : 0<ε) (early : T<B) (fc : ContinuousOn φ (Icc 0 B)) {c : ℝ} (cp : 0<c)
    (floor : ∀ x∈Icc 0 T, c*ε≤A.gap x)
    {J : ℝ → ℝ} (jc : ContinuousOn J (Icc 0 T)) (jet : ∀ x∈Ioo 0 T, HasDerivAt J (ε/A.gap x^2) x) :
    let d := fun x => A.ordinate x-D.ordinate x
    0≤Real.log (d T)-Real.log (d 0)-(J T-J 0) ∧
      Real.log (d T)-Real.log (d 0)-(J T-J 0)≤A.gap T/(c*ε) := by
  let d := fun x => A.ordinate x-D.ordinate x
  let v := fun x => ε*d x/(A.gap x*D.gap x)
  let L := fun x => Real.log (d x)-J x
  have dc : ContinuousOn d (Icc 0 T) := (A.continuous.mono (Icc_subset_Icc_right early.le)).sub D.continuous
  have pos (x : ℝ) (hx : x∈Icc 0 T) : 0<d x := sub_pos.mpr (A.later_above D early fc x hx)
  have lc : ContinuousOn L (Icc 0 T) := (dc.log (fun x hx => (pos x hx).ne')).sub jc
  have positive {x} (hx : x∈Ioo 0 T) : 0<A.gap x ∧ 0<D.gap x := ⟨A.gap_pos ⟨hx.1.le,hx.2.trans early⟩,D.gap_pos ⟨hx.1.le,hx.2⟩⟩
  have dv (x : ℝ) (hx : x∈Ioo 0 T) : HasDerivAt d (v x) x := by
    obtain ⟨p,q⟩ := positive hx
    convert! (A.equation x ⟨hx.1,hx.2.trans early⟩).sub (D.equation x hx) using 1
    change ε*d x/(A.gap x*D.gap x)= -ε/A.gap x- -ε/D.gap x
    field_simp [p.ne',q.ne']; unfold gap d; ring
  have dl (x : ℝ) (hx : x∈Ioo 0 T) : HasDerivAt L (v x/A.gap x) x := by
    obtain ⟨p,q⟩ := positive hx
    have nz := (pos x ⟨hx.1.le,hx.2.le⟩).ne'
    convert! ((dv x hx).log nz).sub (jet x hx) using 1
    dsimp only [v]; field_simp [p.ne',q.ne',nz]; unfold gap d; ring
  have grow {x} (hx : x∈Ioo 0 T) : 0≤v x := div_nonneg (mul_nonneg ep.le (pos _ ⟨hx.1.le,hx.2.le⟩).le)
    (mul_nonneg (positive hx).1.le (positive hx).2.le)
  have low := interval_increment_nonneg D.positive.le lc dl (fun _ hx => div_nonneg (grow hx) (positive hx).1.le)
  have hi := interval_increment_nonneg (f := fun x => d x/(c*ε)-L x) D.positive.le ((dc.div_const _).sub lc)
    (fun x hx => ((dv x hx).div_const _).sub (dl x hx)) (fun x hx => sub_nonneg.mpr
      (div_le_div_of_nonneg_left (grow hx) (mul_pos cp ep) (floor x ⟨hx.1.le,hx.2.le⟩)))
  have endGap : d T=A.gap T := by change _-D.ordinate T=_; rw [D.turn]; rfl
  have start := div_nonneg (pos 0 (left_mem_Icc.mpr D.positive.le)).le (mul_pos cp ep).le
  change 0≤Real.log (d T)-Real.log (d 0)-(J T-J 0) ∧ _
  dsimp only [L] at low hi
  rw [show d T/(c*ε)=A.gap T/(c*ε) by rw [endGap]] at hi
  constructor
  · linarith only [low]
  · change Real.log (d T)-Real.log (d 0)-(J T-J 0)≤A.gap T/(c*ε)
    linarith only [hi,start]

end SparseLienard.UpperTurnGraph
