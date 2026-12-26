module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InsertedLists

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

def RegularLevel (P : ℝ[X]) (Y : ℝ) := ∀ x>0, P.eval x=Y → P.derivative.eval x≠0

theorem RegularLevel.first {P : ℝ[X]} {Y : ℝ} (reg : RegularLevel P Y) (zero : P.eval 0=0)
    (grow : Tendsto P.eval atTop atTop) (yp : 0<Y) : FirstCrossing P 1 Y (firstEntry P Y) := by
  obtain ⟨B,bp,hi⟩ := ((eventually_gt_atTop (0:ℝ)).and (grow.eventually_gt_atTop Y)).exists
  obtain ⟨v,iv,eq⟩ := intermediate_value_Icc bp.le P.continuous.continuousOn ⟨zero.le.trans yp.le,hi.le⟩
  let A := Icc 0 B ∩ P.eval ⁻¹' {Y}
  have comp : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage P.continuous)
  obtain ⟨r,hr,best⟩ := comp.exists_isMinOn (f:=id) ⟨v,iv,eq⟩ continuous_id.continuousOn
  have hit : P.eval r=Y := hr.2
  have rp : 0<r := hr.1.1.lt_of_ne (by rintro rfl; exact yp.ne (zero.symm.trans hit))
  have early (x : ℝ) (hx : x∈Ico 0 r) : P.eval x<Y := by
    by_contra! high
    obtain ⟨z,iz,atZ⟩ := intermediate_value_Icc hx.1 P.continuous.continuousOn ⟨zero.le.trans yp.le,high⟩
    have rz : r≤z := best (show z∈A from ⟨⟨iz.1,(iz.2.trans hx.2.le).trans hr.1.2⟩,atZ⟩)
    exact hx.2.not_ge (rz.trans iz.2)
  have sl : Tendsto (slope P.eval r) (𝓝[<] r) (𝓝 (P.derivative.eval r)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s:=Iio r) (by simp)).mp (P.hasDerivAt r).hasDerivWithinAt
  have sign : 0≤P.derivative.eval r := by
    apply ge_of_tendsto sl
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds rp).filter_mono (nhdsWithin_le_nhds (s:=Iio r))] with z hz pos
    rw [slope_def_field,hit]
    exact (div_pos_of_neg_of_neg (sub_neg.mpr (early z ⟨pos.le,hz⟩)) (sub_neg.mpr hz)).le
  have first : FirstCrossing P 1 Y r := ⟨rp,by simpa using hit,by simpa using early,by simpa using sign.lt_of_ne (reg r rp hit).symm⟩
  exact first.firstEntry_eq.symm ▸ first

/-- A single high tail bound and compact joint continuity exclude every
new critical point at a fixed regular value, including tangencies past
the first transverse crossing. -/
theorem stable_regular_level {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U : ℝ → ℝ[X]} {Y B : ℝ}
    (lim : Tendsto t l (𝓝 0)) (q : Continuous (fun z : ℝ×ℝ => (U z.1).eval z.2))
    (dq : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2))
    (reg : RegularLevel (U 0) Y) (axis : (U 0).eval 0≠Y) (tail : ∀ᶠ i in l, ∀ z≥B, Y<(U (t i)).eval z) :
    ∀ᶠ i in l, RegularLevel (U (t i)) Y := by
  let test := fun p : ℝ×ℝ => ((U p.1).eval p.2-Y)^2+((U p.1).derivative.eval p.2)^2
  have cont : Continuous test := ((q.sub continuous_const).pow 2).add (dq.pow 2)
  have protectedSet : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x∈Icc (0:ℝ) B, 0<test (u,x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have initial : 0<test (0,x) := by
      by_cases eq : (U 0).eval x=Y
      · have xp : 0<x := hx.1.lt_of_ne (by rintro rfl; exact axis eq)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (reg x xp eq))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr eq)) (sq_nonneg _)
    exact cont.continuousAt.eventually_const_lt initial
  filter_upwards [lim.eventually protectedSet,tail] with i safe far x xp eq dx
  rcases le_total x B with inner|past
  · have good := safe x ⟨xp.le,inner⟩
    simp [test,eq,dx] at good
  · exact (far x past).ne' eq

end ClassicalLienard

