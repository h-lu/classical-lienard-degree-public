module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryLaunchCap

public section

/-! A fixed radius just after a regular first crossing replaces the
moving physical turn in the ordinary action. The error is bounded by
the physical initial rise on the crossing interval. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- The least remaining value splits at the right endpoint of a
monotone interval. Both half-line minima are attained. -/
theorem postTurnHeight_split_rise {q : ℝ → ℝ} (qc : Continuous q) (grow : Tendsto q atTop atTop)
    {r d : ℝ} (rd : r ≤ d) (inc : MonotoneOn q (Icc r d)) :
    postTurnHeight q r = min (q r) (postTurnHeight q d) := by
  obtain ⟨v,vR,atV,leastV⟩ := postTurnHeight_attained qc grow r
  obtain ⟨w,wD,atW,leastW⟩ := postTurnHeight_attained qc grow d
  rw [← atV,← atW]
  refine le_antisymm (le_min (leastV r le_rfl) (leastV w (rd.trans wD))) ?_
  rcases le_total v d with vd|dv
  · exact (min_le_left ..).trans (inc (left_mem_Icc.mpr rd) ⟨vR,vd⟩ vR)
  · exact (min_le_right ..).trans (leastW v dv)

/-- The cap on the ordinary cost differs from the height-capped tail
at a fixed point after the crossing by at most the physical climb
loss. Earlier oscillations are allowed below the launch margin. -/
theorem HalfFlight.postTurnHeight_fixed_cut {P : ℝ[X]} {ε σ h y t a d δ : ℝ}
    (H : HalfFlight (field P ε) σ h y) (ep : 0 < ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : t∈Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0))
    (ap : 0 ≤ a) (ad : a<d) (room : Real.sqrt ε*d<δ)
    (before : ∀ x∈Icc 0 a, P.eval (σ*x)≤h-δ) (crest : h<P.eval (σ*d))
    (rise : MonotoneOn (fun x => P.eval (σ*x)) (Icc a d))
    (grow : Tendsto (fun x => P.eval (σ*x)) atTop atTop) :
    let r := σ*H.path t 0
    let q := fun x => P.eval (σ*x)
    r∈Ioo a d ∧ |postTurnHeight q r-cappedTailMinimum q h d| ≤ Real.sqrt ε*d := by
  let r := σ*H.path t 0
  let q := fun x => P.eval (σ*x)
  obtain ⟨v,hv,maxV,low,loss⟩ := H.prefix_max_at_launch ep unit zero tm turn
  have rd : r<d := by
    by_contra! dr
    linarith only [maxV d ⟨ap.trans ad.le,dr⟩,crest,low]
  have bound := loss.trans (mul_le_mul_of_nonneg_left rd.le (Real.sqrt_nonneg ε))
  have av : a<v := by
    by_contra! va
    linarith only [before v ⟨hv.1,va⟩,bound,room]
  have ar := av.trans_le hv.2
  have qr : q r=q v := le_antisymm (maxV r ⟨(H.side t tm).le,le_rfl⟩)
    (rise ⟨av.le,hv.2.trans rd.le⟩ ⟨ar.le,rd.le⟩ hv.2)
  have split := postTurnHeight_split_rise (q := q) (P.continuous.comp (continuous_const.mul continuous_id)) grow rd.le
    (rise.mono (Icc_subset_Icc_left ar.le))
  refine ⟨⟨ar,rd⟩,?_⟩
  change |postTurnHeight q r-min h (postTurnHeight q d)|≤_
  rw [split,qr]
  calc
    _ ≤ |q v-h| := by simpa using abs_min_sub_min_le_max (q v) (postTurnHeight q d) h (postTurnHeight q d)
    _ ≤ _ := by rw [abs_sub_comm,abs_of_nonneg low]; exact bound

end SparseLienard
