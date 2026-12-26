module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily
public import SparseLienard.CanonicalHit
public import SparseLienard.FixedCutAction
public import SparseLienard.CappedCut

public section

/-! Polynomial families of literal classical fields. A transversal bounded
reference arc has a nearby actual first half-return under any such insertion. -/
noncomputable section
namespace SparseLienard
open Filter Set Polynomial Hilbert16Target
open scoped Topology ContDiff

theorem smooth_specialized_field (F : ℝ[X][X]) (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (specialize F z.1) ε) z.2) := by
  let coord := fun z : ℝ × Plane => (z.1,z.2 0)
  have smooth : ContDiff ℝ ∞ coord := by dsimp [coord]; fun_prop
  have value : ContDiff ℝ ∞ (fun z : ℝ × Plane => (specialize F z.1).eval (z.2 0)) :=
    ((specialize_contDiff F ∞).comp smooth : ContDiff ℝ ∞ ((fun z : ℝ × ℝ => (specialize F z.1).eval z.2) ∘ coord))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (specialize F z.1) ε) z.2 0)
    simp only [field_x]
    exact (show ContDiff ℝ ∞ (fun z : ℝ × Plane => z.2 1) by fun_prop).sub value
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (specialize F z.1) ε) z.2 1)
    simp only [field_y]
    fun_prop

/-- The reference trajectory supplies the first-hit domain and excludes a
spurious earlier axis crossing for nearby coefficients and launch heights. -/
theorem continued_physical_hit (F : ℝ[X][X]) {ε σ h b : ℝ}
    (axis0 : (specialize F 0).eval 0=0) (side : σ≠0) (H : HalfFlight (field (specialize F 0) ε) σ h b)
    {ι : Type*} {l : Filter ι} {u v : ι → ℝ} (ul : Tendsto u l (𝓝 0)) (vl : Tendsto v l (𝓝 h)) :
    let X := fun i => field (specialize F (u i)) ε
    Tendsto (fun i => lowerHit (X i) σ (v i)) l (𝓝 b) ∧
      ∀ᶠ i in l, Nonempty (HalfFlight (X i) σ (v i) (lowerHit (X i) σ (v i))) := by
  let X := fun u => field (specialize F u) ε
  have dep : fieldValue (X 0) (axis h) 0≠0 := by simp [X,axis0,H.upper_pos.ne']
  have arr : fieldValue (X 0) (axis b) 0≠0 := by simp [X,axis0,H.lower_neg.ne]
  obtain ⟨B,τ,start,_,smooth,_,arcs⟩ := continue_half X (smooth_specialized_field F ε) H side dep arr
  have coord := ul.prodMk_nhds vl
  have hits : ∀ᶠ i in l, Nonempty (HalfFlight (X (u i)) σ (v i) (B (u i,v i))) :=
    (coord.eventually arcs).mono fun _ ⟨G,_⟩ => ⟨G⟩
  have eq := hits.mono fun _ h => lowerHit_eq h.some
  refine ⟨?_,hits.mp (eq.mono fun _ e h => e ▸ h)⟩
  rw [← start]
  exact (smooth.continuousAt.tendsto.comp coord).congr' (eq.mono fun _ h => h.symm)

/-- Once the exterior is above the old height ceiling, every capped
incoming action and every ordinary prefix uses the same bounded section. -/
theorem old_height_actions_on_cut {q : ℝ → ℝ} (smooth : ContDiff ℝ 1 q) {K H : ℝ} (kp : 0≤K)
    (tail : ∀ x≥K, H≤q x) (g : ℝ[X]) {h : ℝ} (height : h≤H) :
    (∀ x≤K, cappedTailMinimum q h x=min h (suffixMin q K x)) ∧
    (∀ A≥K, cappedInwardAction q g h A=cappedInwardAction q g h K) ∧
    ∀ d∈Icc 0 K, cappedInwardAction q g (cappedTailMinimum q h d) d =
      inwardWeightedAction (fun x => min h (suffixMin q K x)) g d := by
  have above := fun x hx => height.trans (tail x hx)
  exact ⟨fun _ hx => cappedTailMinimum_eq_finite hx smooth.continuous.continuousOn above,
    fun _ hA => capped_action_cut g smooth kp hA above,
    fun _ hd => capped_action_prefix smooth.continuous g hd.1 hd.2 h above⟩

end SparseLienard
