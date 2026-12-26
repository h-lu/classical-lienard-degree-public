module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingGraph

@[expose] public section

/-! Intercept comparison and uniform finite-cut errors for incoming graphs.
The ordinary-limit comparison uses the same physical returns as the
definition of `lowerHit`. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem InwardGraphOn.order_at_cuts {q y z : ℝ → ℝ} {ε a b : ℝ}
    (ab : a≤b) (qc : ContinuousOn q (Icc a b))
    (Y : InwardGraphOn q ε (Icc a b) y) (Z : InwardGraphOn q ε (Icc a b) z) :
    y a ≤ z a ↔ y b ≤ z b := by
  rw [← sub_nonpos,← sub_nonpos (a := y b), Y.transport ab qc Z]
  constructor
  · exact fun le => mul_nonpos_of_nonpos_of_nonneg le (Real.exp_pos _).le
  · exact fun le => nonpos_of_mul_nonpos_left le (Real.exp_pos _)

theorem IncomingGraph.strict_order {q y z : ℝ → ℝ} {ε h k a : ℝ}
    (qc : ContinuousOn q (Ici 0)) (Y : IncomingGraph q ε h y) (Z : IncomingGraph q ε k z)
    (hk : h<k) (ha : 0≤a) : y a<z a := by
  by_contra! rev
  have order : ∀ᶠ b : ℝ in atTop, z b≤y b := by
    filter_upwards [eventually_ge_atTop a] with b ab
    have sub : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
    exact ((Z.graph.mono sub).order_at_cuts ab (qc.mono sub) (Y.graph.mono sub)).mp rev
  exact hk.not_ge (le_of_tendsto_of_tendsto Z.atInfinity Y.atInfinity order)

theorem IncomingGraph.contract_height {q y z : ℝ → ℝ} {ε h k a : ℝ}
    (he : 0≤ε) (qc : ContinuousOn q (Ici 0)) (Y : IncomingGraph q ε h y)
    (Z : IncomingGraph q ε k z) (ha : 0≤a) : |y a-z a| ≤ |h-k| := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (Y.atInfinity.sub Z.atInfinity).abs
  filter_upwards [eventually_ge_atTop a] with b ab
  have sub : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  exact (Y.graph.mono sub).contract he ha ab (qc.mono sub) (Z.graph.mono sub)

/-- The bound is uniform over all terminal heights below `H` and all
profiles sharing the given lower envelope above `R`. -/
theorem IncomingGraph.tail_height {q y : ℝ → ℝ} {ε c d h H R : ℝ}
    (Y : IncomingGraph q ε h y) (he : 0≤ε) (hc : 0<c) (hd : 2<d) (hR : 0<R)
    (cap : h≤H) (tall : 2*H ≤ c*R^d) (tail : ∀ x≥R, c*x^d ≤ q x) :
    0 ≤ h-y R ∧ h-y R ≤ inwardTailBound ε c d R := by
  refine ⟨sub_nonneg.mpr (Y.le_height he hR.le),?_⟩
  apply le_of_tendsto (Y.atInfinity.sub_const (y R))
  filter_upwards [eventually_ge_atTop R] with b rb
  have sub : Icc R b ⊆ Ici 0 := fun _ hx => hR.le.trans hx.1
  have estimate := (Y.graph.mono sub).tail_loss he hc hd hR rb tall (fun x hx => tail x hx.1)
    ((Y.le_height he (hR.le.trans rb)).trans cap)
  exact estimate.2.trans (sub_le_self _ (inwardTailBound_nonneg he hc hd (hR.le.trans rb)))

/-- Shooting from a finite cut controls the error on the entire segment
through its actual axis intercept. The launch error is allowed to be nonzero. -/
theorem IncomingGraph.cutoff_error {q y z : ℝ → ℝ} {ε c d h H R : ℝ}
    (Y : IncomingGraph q ε h y) (Z : InwardGraphOn q ε (Icc 0 R) z)
    (qc : ContinuousOn q (Icc 0 R)) (he : 0≤ε) (hc : 0<c) (hd : 2<d) (hR : 0<R)
    (cap : h≤H) (tall : 2*H ≤ c*R^d) (tail : ∀ x≥R, c*x^d ≤ q x) :
    ∀ x ∈ Icc 0 R, |z x-y x| ≤ |z R-h|+inwardTailBound ε c d R := by
  intro x hx
  have cmp := (Z.mono (Icc_subset_Icc_left hx.1)).contract he hx.1 hx.2
    (qc.mono (Icc_subset_Icc_left hx.1)) (Y.graph.mono (fun _ hu => hx.1.trans hu.1))
  have loss := Y.tail_height he hc hd hR cap tall tail
  exact cmp.trans ((abs_sub_le (z R) h (y R)).trans (add_le_add_right
    ((abs_of_nonneg loss.1).le.trans loss.2) _))

/-- Each finite height prescribes one graph on the radial half-line. -/
structure IncomingFamily (q : ℝ → ℝ) (ε : ℝ) where
  curve : ℝ → ℝ → ℝ
  solves : ∀ h, IncomingGraph q ε h (curve h)

def IncomingFamily.intercept {q : ℝ → ℝ} {ε : ℝ} (F : IncomingFamily q ε) (h : ℝ) := F.curve h 0

theorem IncomingFamily.strictMono {q : ℝ → ℝ} {ε : ℝ} (F : IncomingFamily q ε)
    (qc : ContinuousOn q (Ici 0)) : StrictMono F.intercept :=
  fun h k hk => (F.solves h).strict_order qc (F.solves k) hk le_rfl

theorem IncomingFamily.lipschitz {q : ℝ → ℝ} {ε : ℝ} (F : IncomingFamily q ε)
    (he : 0≤ε) (qc : ContinuousOn q (Ici 0)) : LipschitzWith 1 F.intercept := by
  apply LipschitzWith.of_dist_le_mul
  intro h k
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,IncomingFamily.intercept] using
    (F.solves h).contract_height he qc (F.solves k) (a := 0) le_rfl

/-- The incoming family for a coercive polynomial is constructed for
every height. Its intercept is independent of the representatives. -/
def polynomialIncomingFamily {P : ℝ[X]} {ε σ c d K : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) :
    IncomingFamily (fun x => P.eval (σ*x)) ε where
  curve h := (incoming_graph_exists divisible he unit hc hd tail h).choose
  solves h := (incoming_graph_exists divisible he unit hc hd tail h).choose_spec

/-- At every finite height, the incoming intercept is strictly below the
infinite-launch limit of the actual ordinary half-returns. -/
theorem IncomingGraph.intercept_lt_ordinary {P : ℝ[X]} {ε σ c d K h : ℝ} {y : ℝ → ℝ}
    (Y : IncomingGraph (fun x => P.eval (σ*x)) ε h y) (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) : y 0 < ordinaryLimit P ε σ := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨z,Z⟩ := incoming_graph_exists divisible he unit hc hd tail (h+1)
  apply ((Y.strict_order qc.continuousOn Z (by linarith) (a := 0) le_rfl)).trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ordinary_return_limit divisible he unit hc hd.le tail).2.1
  obtain ⟨m,_,profile⟩ := quadratic_minorant_of_power_tail hc hd.le tail
  obtain ⟨R,large,scale⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop ((h+1-m+ε/(2*c))/c))).exists
  have r0 := zero_le_one.trans large
  have sq : R≤R^2 := by nlinarith only [mul_nonneg r0 (sub_nonneg.mpr large)]
  have lift : h+1 ≤ m-ε/(2*c)+c*R^2 := by
    linarith [(div_le_iff₀ hc).mp scale,mul_le_mul_of_nonneg_left sq hc.le]
  filter_upwards [ordinary_leg_on_cut divisible he unit hc hd.le tail profile r0] with β leg
  obtain ⟨g,G,hit,low⟩ := leg
  rw [← hit]
  apply ((Z.graph.mono Icc_subset_Ici_self).order_at_cuts r0 qc.continuousOn G).mpr
  exact (Z.le_height he.le r0).trans (lift.trans (low R (right_mem_Icc.mpr r0)))

/-- For all sufficiently large cuts and simultaneously for every height
below the ceiling, an exact finite shot exists and approximates the global
graph over the entire cut with one and the same error bound. -/
theorem IncomingFamily.uniform_finite_cuts {P : ℝ[X]} {ε σ c d K : ℝ}
    (F : IncomingFamily (fun x => P.eval (σ*x)) ε) (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (H : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ h≤H, ∃ z : ℝ → ℝ,
      InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) z ∧ z R=h ∧
      ∀ x ∈ Icc 0 R, |z x-F.curve h x| ≤ inwardTailBound ε c d R := by
  filter_upwards [inward_cuts_of_power_tail divisible he unit hc hd.le tail H, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop K, eventually_tail_dominates_height hc (by linarith : 0<d) H] with R shots rp kr tall
  intro h hh
  obtain ⟨z,Z,last⟩ := shots h hh
  refine ⟨z,Z,last,?_⟩
  simpa only [last,sub_self,abs_zero,zero_add] using (F.solves h).cutoff_error Z
    (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn he.le hc hd rp hh tall
    (fun x hx => tail x (kr.trans hx))

end SparseLienard
