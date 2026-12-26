module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompletedValleys

@[expose] public section

/-! Geometry of the last crest and floor after a finite completed prefix.
A regular height gives a window around the first increasing crossing. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

/-- The regular open rises and the last descent of the radial polynomial. -/
structure LastValley (E : ℝ[X]) (u p c : ℝ) : Prop where
  start_lt : u<p
  peak_lt : p<c
  rise : StrictMonoOn E.eval (Icc u p)
  fall : StrictAntiOn E.eval (Icc p c)
  tail : StrictMonoOn E.eval (Ici c)
  critical : E.derivative.eval c=0
  first_regular : ∀ x∈Ioo u p, E.derivative.eval x≠0
  last_regular : ∀ x>c, E.derivative.eval x≠0

/-- A crest and its following floor, with a regular first rise. -/
structure ValleyBend (E : ℝ[X]) (u p c : ℝ) : Prop where
  start_lt : u<p
  peak_lt : p<c
  rise : StrictMonoOn E.eval (Icc u p)
  fall : StrictAntiOn E.eval (Icc p c)
  critical : E.derivative.eval c=0
  first_regular : ∀ x∈Ioo u p, E.derivative.eval x≠0

theorem LastValley.bend {E : ℝ[X]} {u p c : ℝ} (S : LastValley E u p c) : ValleyBend E u p c :=
  ⟨S.start_lt,S.peak_lt,S.rise,S.fall,S.critical,S.first_regular⟩

theorem window_on_regular_rise {E : ℝ[X]} {u v p h : ℝ} (un : 0≤u)
    (uv : u<v) (vp : v<p) (hit : E.eval v=h) (early : ∀ x∈Icc 0 u, E.eval x<h)
    (rise : StrictMonoOn E.eval (Icc u p)) (reg : ∀ x∈Ioo u p, E.derivative.eval x≠0) :
    ∃ W : FirstCrossingWindow E h, v<W.right ∧ W.right<p := by
  obtain ⟨l,ul,lv⟩ := exists_between uv
  obtain ⟨d,vd,dp⟩ := exists_between vp
  have hm : v∈Icc u p := ⟨uv.le,vp.le⟩
  have before (x : ℝ) (hx : x∈Icc 0 l) : E.eval x<h := by
    rcases le_total x u with xu|ux
    · exact early x ⟨hx.1,xu⟩
    · exact (rise ⟨ux,hx.2.trans (lv.trans vp).le⟩ hm (hx.2.trans_lt lv)).trans_eq hit
  refine ⟨⟨l,d,un.trans ul.le,lv.trans vd,before,hit.symm.trans_lt (rise hm ⟨(uv.trans vd).le,dp.le⟩ vd),?_⟩,vd,dp⟩
  intro x hx
  have loc : x∈Ioo u p := ⟨ul.trans_le hx.1,hx.2.trans_lt dp⟩
  have nn : 0≤deriv E.eval x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds loc.1 loc.2)]
    exact rise.monotoneOn.derivWithin_nonneg
  rw [(E.hasDerivAt x).deriv] at nn
  exact lt_of_le_of_ne nn (reg x loc).symm

namespace ValleyBend
variable {E : ℝ[X]} {u a p c v h : ℝ} (S : ValleyBend E u p c)
include S

theorem above_skip (ap : a∈Ioo u p) (level : E.eval a=E.eval c) :
    ∀ y∈Ioo a c, E.eval c<E.eval y := by
  intro y hy
  rcases le_total y p with yp|py
  · exact level.symm.trans_lt (S.rise ⟨ap.1.le,ap.2.le⟩ ⟨(ap.1.trans hy.1).le,yp⟩ hy.1)
  · exact S.fall ⟨py,hy.2.le⟩ (right_mem_Icc.mpr S.peak_lt.le) hy.2

theorem past_low_inverse (vp : v∈Ioo u p) (hit : E.eval v=h) (low : h<E.eval c)
    (floor_min : ∀ y>c, E.eval c<E.eval y) :
    ∀ y>v, h<E.eval y := by
  intro y vy
  rcases le_total y p with yp|py
  · exact hit.symm.trans_lt (S.rise ⟨vp.1.le,vp.2.le⟩ ⟨(vp.1.trans vy).le,yp⟩ vy)
  rcases le_or_gt y c with yc|cy
  · exact low.trans_le (S.fall.antitoneOn ⟨py,yc⟩ (right_mem_Icc.mpr S.peak_lt.le) yc)
  · exact low.trans (floor_min y cy)

theorem before_high_inverse (early : ∀ y∈Icc 0 u, E.eval y<h) (high : E.eval p<h) :
    ∀ y∈Icc 0 c, E.eval y<h := by
  intro y hy
  rcases le_total y u with yu|uy
  · exact early y ⟨hy.1,yu⟩
  rcases le_total y p with yp|py
  · exact (S.rise.monotoneOn ⟨uy,yp⟩ (right_mem_Icc.mpr S.start_lt.le) yp).trans_lt high
  · exact (S.fall.antitoneOn (left_mem_Icc.mpr S.peak_lt.le) ⟨py,hy.2⟩ py).trans_lt high

def complete (H : ValleyHistory E u) (ap : a∈Ioo u p) (level : E.eval a=E.eval c) : ValleyHistory E c :=
  H.snoc a c ap.1 (ap.2.trans S.peak_lt) (S.rise.mono (Icc_subset_Icc_right ap.2.le)) level
    (S.above_skip ap level) S.critical

end ValleyBend

namespace LastValley
variable {E : ℝ[X]} {u a p c v h : ℝ} (S : LastValley E u p c)
include S

theorem above_skip (ap : a∈Ioo u p) (level : E.eval a=E.eval c) :
    ∀ y∈Ioo a c, E.eval c<E.eval y := S.bend.above_skip ap level

theorem past_low_inverse (vp : v∈Ioo u p) (hit : E.eval v=h) (low : h<E.eval c) :
    ∀ y>v, h<E.eval y :=
  S.bend.past_low_inverse vp hit low (fun _ cy => S.tail (Set.mem_Ici.mpr (le_refl c)) cy.le cy)

theorem before_high_inverse (early : ∀ y∈Icc 0 u, E.eval y<h) (high : E.eval p<h) :
    ∀ y∈Icc 0 c, E.eval y<h := S.bend.before_high_inverse early high

def complete (H : ValleyHistory E u) (ap : a∈Ioo u p) (level : E.eval a=E.eval c) : ValleyHistory E c :=
  S.bend.complete H ap level

end LastValley
end SparseLienard
