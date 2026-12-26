module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Exterior
public import SparseLienard.RadialDeficitRatio
import all SparseLienard.UpperDeficitTransport

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial MeasureTheory SparseLienard
open scoped Topology
open SparseLienard.UpperTurnGraph
open private difference_eq from SparseLienard.UpperDeficitTransport

/-- Start the upper graph at a positive potential and keep its true turn. -/
def cutUpper {φ : ℝ → ℝ} {ε T h c : ℝ} (G : UpperTurnGraph φ ε T h) (cp : 0≤c) (before : c<T) :
    UpperTurnGraph (fun x => φ (c+x)) ε (T-c) (G.ordinate c) where
  ordinate x := G.ordinate (c+x)
  positive := sub_pos.mpr before
  continuous := G.continuous.comp (continuous_const.add continuous_id).continuousOn
    (fun x hx => ⟨add_nonneg cp hx.1,by have := hx.2; linarith⟩)
  launch := by simp
  turn := by simpa only [add_sub_cancel] using G.turn
  above := fun x hx => G.above (c+x) ⟨add_nonneg cp hx.1,by have := hx.2; linarith⟩
  equation := by
    intro x hx
    have loc : c+x∈Ioo 0 T := ⟨add_pos_of_nonneg_of_pos cp hx.1,by have := hx.2; linarith⟩
    convert! (G.equation _ loc).comp x ((hasDerivAt_id x).const_add c) using 1; ring

private theorem upper_antitone {φ : ℝ → ℝ} {ε T h : ℝ} (G : UpperTurnGraph φ ε T h) (ep : 0<ε) :
    AntitoneOn G.ordinate (Icc 0 T) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) G.continuous (f':=fun x => -ε/(G.ordinate x-φ x))
  · intro x hx; rw [interior_Icc] at hx; exact (G.equation _ hx).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep.le) (G.gap_pos ⟨hx.1.le,hx.2⟩).le

/-- Passing a higher point gives a fixed positive gap throughout the
axis strip, even for a potential profile with a square-root term there. -/
private theorem crest_floor {φ : ℝ → ℝ} {ε T h c p δ : ℝ} (G : UpperTurnGraph φ ε T h) (ep : 0<ε)
    (cp : 0≤c) (order : c≤p) (pt : p<T) (high : ∀ x∈Icc 0 c, φ x+δ≤φ p) :
    ∀ x∈Icc 0 c, δ≤G.gap x := by
  intro x hx
  have pp := cp.trans order
  have crestHigh := G.above p ⟨pp,pt⟩
  have before := upper_antitone G ep ⟨hx.1,(hx.2.trans order).trans pt.le⟩ ⟨pp,pt.le⟩ (hx.2.trans order)
  unfold UpperTurnGraph.gap
  linarith only [high x hx,crestHigh,before]

/-- The logarithmic change of a pair of true upper ordinates between
the axis and the regular annulus is bounded by ε c/δ². -/
theorem axis_log_transport {φ : ℝ → ℝ} {ε B T k h c p δ : ℝ}
    (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h) (ep : 0<ε) (tb : T<B)
    (fc : ContinuousOn φ (Icc 0 B)) (cp : 0≤c) (order : c≤p) (pt : p<T) (dp : 0<δ)
    (high : ∀ x∈Icc 0 c, φ x+δ≤φ p) :
    Real.log (A.ordinate c-D.ordinate c)-Real.log (k-h)∈Icc 0 (ε/δ^2*c) := by
  have ct := order.trans_lt pt
  have lowerA := crest_floor A ep cp order (pt.trans tb) high
  have lowerD := crest_floor D ep cp order pt high
  have upper : h<k := by
    have yes := A.later_above D tb fc 0 (left_mem_Icc.mpr D.positive.le)
    rwa [A.launch,D.launch] at yes
  have eq := difference_eq A D tb fc (show c∈Ico 0 T from ⟨cp,ct⟩)
  rw [A.launch,D.launch] at eq
  rw [eq,Real.log_mul (sub_pos.mpr upper).ne' (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
  have pos (x : ℝ) (hx : x∈Icc 0 c) := mul_pos (dp.trans_le (lowerA x hx)) (dp.trans_le (lowerD x hx))
  have bound (x : ℝ) (hx : x∈Icc 0 c) : ε/(A.gap x*D.gap x)≤ε/δ^2 := by
    apply div_le_div_of_nonneg_left ep.le (sq_pos_of_pos dp)
    rw [sq]; exact mul_le_mul (lowerA x hx) (lowerD x hx) dp.le (dp.trans_le (lowerA x hx)).le
  have cont : ContinuousOn (fun x => ε/(A.gap x*D.gap x)) (Icc 0 c) := continuousOn_const.div
    (((A.gap_continuous fc).mono (Icc_subset_Icc_right (ct.trans tb).le)).mul
      ((D.gap_continuous (fc.mono (Icc_subset_Icc_right tb.le))).mono (Icc_subset_Icc_right ct.le))) (fun x hx => (pos x hx).ne')
  refine ⟨intervalIntegral.integral_nonneg cp (fun x hx => div_nonneg ep.le (pos x hx).le),?_⟩
  have le := intervalIntegral.integral_mono_on (μ:=volume) cp (cont.intervalIntegrable_of_Icc cp)
    (g:=fun _ : ℝ => ε/δ^2) (intervalIntegrable_const) bound
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm c] using le

end ClassicalLienard

