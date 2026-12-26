module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ReturningLeg
public import SparseLienard.InwardTail

@[expose] public section

/-! Prescribed finite height at infinity for the inward equation. The
construction uses finite physical returning legs as barriers and backward
contraction. Representatives are unique on the closed radial half-line. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- A solution on the entire inward radial half-line with its terminal height. -/
structure IncomingGraph (q : ℝ → ℝ) (ε h : ℝ) (y : ℝ → ℝ) : Prop where
  graph : InwardGraphOn q ε (Ici 0) y
  atInfinity : Tendsto y atTop (𝓝 h)

theorem IncomingGraph.unique {q y z : ℝ → ℝ} {ε h : ℝ} (he : 0≤ε)
    (qc : ContinuousOn q (Ici 0)) (Y : IncomingGraph q ε h y) (Z : IncomingGraph q ε h z) :
    EqOn y z (Ici 0) :=
  inward_unique_at_infinity he qc Y.graph Z.graph Y.atInfinity Z.atInfinity

theorem IncomingGraph.le_height {q y : ℝ → ℝ} {ε h a : ℝ} (Y : IncomingGraph q ε h y)
    (he : 0≤ε) (ha : 0≤a) : y a≤h := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds Y.atInfinity
  filter_upwards [eventually_ge_atTop a] with b ab
  have G := Y.graph.mono (show Icc a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1)
  exact (G.monotoneOn he ha) (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

/-- Assemble finite inward shots into a global graph. The hypotheses here
are local ODE facts for a general profile. The polynomial application
below supplies the shots from literal trajectories. -/
theorem incoming_graph_of_cuts {q : ℝ → ℝ} {ε c d K h : ℝ} (qc : ContinuousOn q (Ici 0))
    (he : 0≤ε) (hc : 0<c) (hd : 2<d) (tail : ∀ r≥K, c*r^d ≤ q r)
    (shots : ∀ᶠ R : ℝ in atTop, ∀ u ≤ h, ∃ y : ℝ → ℝ, InwardGraphOn q ε (Icc 0 R) y ∧ y R=u) :
    ∃ y : ℝ → ℝ, IncomingGraph q ε h y := by
  let B := inwardTailBound ε c d
  have tendB : Tendsto B atTop (𝓝 0) := inwardTailBound_tendsto hd ε c
  obtain ⟨S,hS⟩ := (shots.and ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height hc (by linarith : 0<d) h)))).exists_forall_of_atTop
  let R := fun n : ℕ => S+n
  have geS (n : ℕ) : S ≤ R n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have pos (n : ℕ) : 0 < R n := (hS _ (geS n)).2.1
  have cofinal : Tendsto R atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M-S)] with n hn
    dsimp [R]; linarith
  have inc : Monotone R := fun _ _ nm => add_le_add_right (Nat.cast_le.mpr nm) _
  choose z graphs terminal using fun n : ℕ => (hS _ (geS n)).1 h le_rfl
  have loss (n : ℕ) {a : ℝ} (sa : S≤a) (an : a≤R n) : 0 ≤ h-z n a ∧ h-z n a ≤ B a := by
    obtain ⟨_,apos,ak,tall⟩ := hS _ sa
    have G := (graphs n).mono (Icc_subset_Icc_left (b := R n) apos.le)
    have bound := G.tail_loss he hc hd apos an tall (fun x hx => tail x (ak.trans hx.1)) (terminal n).le
    rw [terminal n] at bound
    exact ⟨bound.1,bound.2.trans (sub_le_self _ (inwardTailBound_nonneg he hc hd (pos n).le))⟩
  have compare (x : ℝ) (hx : 0≤x) (n m : ℕ) (nm : n ≤ m) (xn : x≤R n) :
      |z m x-z n x| ≤ B (R n) := by
    have nr := inc nm
    have sub : Icc x (R n) ⊆ Ici 0 := fun _ hv => hx.trans hv.1
    have cmp := ((graphs m).mono (Icc_subset_Icc hx nr)).contract he hx xn (qc.mono sub)
      ((graphs n).mono (Icc_subset_Icc_left hx))
    rw [terminal n,abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (loss m (geS n) nr).1))] at cmp
    linarith [(loss m (geS n) nr).2]
  have seq (x : ℝ) (hx : 0≤x) : CauchySeq (fun n => z n x) := by
    apply Metric.cauchySeq_iff'.mpr
    intro η ep
    obtain ⟨N,small,large⟩ := (((tendB.comp cofinal).eventually_lt_const ep).and
      (cofinal.eventually_ge_atTop x)).exists
    exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (compare x hx N n hn large).trans_lt small⟩
  let y := fun x : ℝ => limUnder atTop (fun n => z n x)
  have conv (x : ℝ) (hx : 0≤x) : Tendsto (fun n => z n x) atTop (𝓝 (y x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (seq x hx))
  have upper (x : ℝ) (hx : 0≤x) : y x≤h := by
    apply le_of_tendsto (conv x hx)
    filter_upwards [cofinal.eventually_ge_atTop x] with n xn
    rw [← terminal n]
    exact (graphs n).monotoneOn he le_rfl ⟨hx,xn⟩ (right_mem_Icc.mpr (pos n).le) xn
  have finite (a : ℝ) (sa : S≤a) : InwardGraphOn q ε (Icc 0 a) y := by
    have apos := (hS _ sa).2.1
    obtain ⟨g,G,ga⟩ := (hS _ sa).1 (y a) (upper a apos.le)
    have eq : EqOn y g (Icc 0 a) := by
      intro x hx
      have cmp : ∀ᶠ n : ℕ in atTop, |z n x-g x| ≤ |z n a-g a| := by
        filter_upwards [cofinal.eventually_ge_atTop a] with n an
        exact ((graphs n).mono (Icc_subset_Icc hx.1 an)).contract he hx.1 hx.2
          (qc.mono (fun _ hu => hx.1.trans hu.1)) (G.mono (Icc_subset_Icc_left hx.1))
      have le := le_of_tendsto_of_tendsto ((conv x hx.1).sub_const (g x)).abs
        ((conv a apos.le).sub_const (g a)).abs cmp
      rw [ga,sub_self,abs_zero,abs_nonpos_iff] at le
      exact sub_eq_zero.mp le
    refine ⟨G.continuous.congr eq,fun x hx => (eq hx).trans_lt (G.below x hx),?_⟩
    intro x hx
    rw [eq (interior_subset hx)]
    exact (G.equation x hx).congr_of_eventuallyEq (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun _ ht => eq ht))
  refine ⟨y,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x hx
    let a := max S (x+1)
    have xa : x<a := lt_of_lt_of_le (by linarith) (le_max_right S (x+1))
    apply ((finite a (le_max_left _ _)).continuous x ⟨hx,xa.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds xa))
  · intro x hx
    exact (finite (max S x) (le_max_left _ _)).below x ⟨hx,le_max_right _ _⟩
  · intro x hx
    rw [interior_Ici] at hx
    apply (finite (max S (x+1)) (le_max_left _ _)).equation
    rw [interior_Icc]; exact ⟨hx,lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  · have estimates : ∀ᶠ x : ℝ in atTop, 0 ≤ h-y x ∧ h-y x ≤ B x := by
      filter_upwards [eventually_ge_atTop S] with x sx
      have xpos := (hS _ sx).2.1
      refine ⟨sub_nonneg.mpr (upper x xpos.le),?_⟩
      apply le_of_tendsto (tendsto_const_nhds.sub (conv x xpos.le))
      filter_upwards [cofinal.eventually_ge_atTop x] with n xn
      exact (loss n sx xn).2
    have zero : Tendsto (fun x => h-y x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendB (estimates.mono fun _ => And.left)
        (estimates.mono fun _ => And.right)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := h)).sub zero

/-- Every polynomial profile in Lemma 2.3 admits the inward solution
with any prescribed finite height. -/
theorem incoming_graph_exists {P : ℝ[X]} {ε σ c d K : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) (h : ℝ) :
    ∃ y : ℝ → ℝ, IncomingGraph (fun x => P.eval (σ*x)) ε h y :=
  incoming_graph_of_cuts (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    he.le hc hd tail (inward_cuts_of_power_tail divisible he unit hc hd.le tail h)

end SparseLienard
