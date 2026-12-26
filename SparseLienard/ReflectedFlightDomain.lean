module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UpperReturn
public import SparseLienard.Envelope
public import SparseLienard.PeriodicSection
public import SparseLienard.FiniteFlight

public section

/-! Downward closure of the physical launch domain when the reflected
primitive is coercive. Any strict comparison then isolates every marked
periodic image, including marks above or below the comparison launch. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology
attribute [local irreducible] field lowerHit

theorem HalfFlight.below_of_reflected_tail {P : ℝ[X]} {σ h b : ℝ} (F : HalfFlight (field P 1) σ h b)
    (dvd : X^2∣P) (unit : σ*σ=1) (tail : Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    {v : ℝ} (loc : v∈Ioc 0 h) : ∃ l, Nonempty (HalfFlight (field P 1) σ v l) := by
  have sn : σ≠0 := by rintro rfl; norm_num at unit
  have negD : X^2∣-P := dvd_neg.mpr dvd
  let hit := lowerHit (field (-P) 1) σ
  have zero : (-P).eval 0=0 := by obtain ⟨Q,eq⟩ := negD; simp [eq]
  have shots (x : ℝ) (xp : 0<x) := halfFlight_of_coercive negD zero_lt_one unit xp tail
  obtain ⟨G,_⟩ := F.exists_flip
  have last : hit (-b)= -h := lowerHit_eq G
  have close := (lowerHit_tendsto_zero negD unit).eventually (Ioi_mem_nhds (neg_lt_zero.mpr loc.1))
  have bound := (show ∀ᶠ x in 𝓝 (0:ℝ), x< -b from Iio_mem_nhds (neg_pos.mpr F.lower_neg)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨x,xp,small,early⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and (bound.and close)).exists
  have cont : ContinuousOn hit (Icc x (-b)) := by
    intro y hy
    obtain ⟨_,⟨S⟩⟩ := shots y (xp.trans_le hy.1)
    exact (analytic_lowerHit zero sn S).continuousAt.continuousWithinAt
  obtain ⟨y,hy,atV⟩ := intermediate_value_Icc' small.le cont (show -v∈Icc (hit (-b)) (hit x) from
    ⟨last ▸ neg_le_neg loc.2,early.le⟩)
  obtain ⟨k,⟨S⟩⟩ := shots y (xp.trans_le hy.1)
  have eq : k= -v := (lowerHit_eq S).symm.trans atV
  obtain ⟨V,_⟩ := S.exists_flip
  exact ⟨-y,⟨by simpa only [eq,neg_neg] using V⟩⟩

theorem isolated_mark_of_reflected_tails {P : ℝ[X]} (dvd : X^2∣P)
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    {O : Set Plane} {h v : ℝ} (cycle : PeriodicOrbit (field P 1) O) (mark : O∩upperAxis={axis h})
    (launch : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ b, Nonempty (HalfFlight (field P 1) σ h b))
    (test : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ b, Nonempty (HalfFlight (field P 1) σ v b))
    (strict : lowerHit (field P 1) 1 v≠lowerHit (field P 1) (-1) v) : IsolatedOrbit (field P 1) O := by
  let K := Ioc 0 (max h v)
  have hp := (launch 1 (.inl rfl)).choose_spec.some.upper_pos
  have vp := (test 1 (.inl rfl)).choose_spec.some.upper_pos
  have domain (x : ℝ) (hx : x∈K) (σ : ℝ) (side : σ=1 ∨ σ= -1) := by
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have last : ∃ b, Nonempty (HalfFlight (field P 1) σ (max h v) b) := by
      rcases le_total h v with le|le
      · rw [max_eq_right le]; exact test σ side
      · rw [max_eq_left le]; exact launch σ side
    exact last.choose_spec.some.below_of_reflected_tail dvd unit (tail σ side) hx
  apply isolated_orbit_of_analytic_gap dvd zero_lt_one cycle mark
    (show h∈K from ⟨hp,le_max_left ..⟩) isPreconnected_Ioc _ ⟨v,⟨vp,le_max_right ..⟩,strict⟩
  intro y inside
  have zero : P.eval 0=0 := by obtain ⟨Q,eq⟩ := dvd; simp [eq]
  exact (analytic_lowerHit zero one_ne_zero (domain y inside 1 (.inl rfl)).choose_spec.some).sub
    (analytic_lowerHit zero (by norm_num) (domain y inside (-1) (.inr rfl)).choose_spec.some)

end SparseLienard
