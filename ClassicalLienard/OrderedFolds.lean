module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RetainedIncoming

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open Octic (largestEntry prefixAction deletion)

/-- The radial pieces of (H1)–(H2) used by the incoming action. The pair
(r,q) is the inner landing and its equal-height outer minimum. -/
inductive FoldChain (P : ℝ[X]) : ℝ → List (ℝ×ℝ) → Prop
  | tail {lo} (rise : MonotoneOn P.eval (Ici lo)) : FoldChain P lo []
  | well {lo r q ws} (landing : lo<r) (well : r<q) (rise : MonotoneOn P.eval (Icc lo r))
      (same : P.eval r=P.eval q) (floor : ∀ x≥r, P.eval q≤P.eval x)
      (next : FoldChain P q ws) : FoldChain P lo ((r,q)::ws)

def passedJumps (Q : ℝ[X]) (Y : ℝ) (ws : List (ℝ×ℝ)) : List (ℝ×ℝ) :=
  ws.filter (fun j => decide (Q.eval j.2<Y))

theorem FoldChain.radii {P : ℝ[X]} {lo : ℝ} {ws : List (ℝ×ℝ)} (F : FoldChain P lo ws) :
    ∀ j∈ws, lo<j.1 ∧ j.1<j.2 := by
  induction F with
  | tail => simp
  | well lr rq _ _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with e|mem
    · exact e ▸ ⟨lr,rq⟩
    · have further := ih j mem
      exact ⟨(lr.trans rq).trans further.1,further.2⟩

private theorem passed_nil {P : ℝ[X]} {Y : ℝ} {ws : List (ℝ×ℝ)}
    (low : ∀ j∈ws, Y≤P.eval j.2) : passedJumps P Y ws=[] := by
  induction ws with
  | nil => rfl
  | cons j js ih =>
    have before := (low j List.mem_cons_self).not_gt
    have rest := ih (fun x hx => low x (List.mem_cons_of_mem _ hx))
    simpa [passedJumps,before] using rest

/-- All and only minima strictly below a regular entrance are passed.
The path certificate is built from the fold geometry rather than
required independently at each launch height. -/
theorem FoldChain.path {P : ℝ[X]} {Y : ℝ} (zero : P.eval 0=0) (grow : Tendsto P.eval atTop atTop)
    (yp : 0<Y) {lo : ℝ} {ws : List (ℝ×ℝ)} (F : FoldChain P lo ws)
    (before : lo≤largestEntry P Y) (reg : ∀ j∈ws, Y≠P.eval j.2) {old : List (ℝ×ℝ)}
    (prev : RetainedPath P lo old) :
    RetainedPath P (largestEntry P Y) ((passedJumps P Y ws).reverse++old) := by
  obtain ⟨_,hit,later⟩ := largest_entry_spec zero grow yp
  induction F generalizing old with
  | tail rise => exact prev.rise before (rise.mono Icc_subset_Ici_self)
  | @well lo r q ws lr rq rise eq floor next ih =>
    by_cases higher : P.eval q<Y
    · have qv : q<largestEntry P Y := by
        by_contra! late
        rcases late.eq_or_lt with h|lt
        · exact higher.ne ((congrArg P.eval h).symm.trans hit)
        · exact higher.asymm (later q lt)
      have start := (prev.rise lr.le rise).jump rq.le eq.symm (fun x hx => eq.symm ▸ floor x hx.1)
      have path := ih qv.le (fun x hx => reg x (List.mem_cons_of_mem _ hx)) start
      simpa [passedJumps,higher,List.reverse_cons,List.append_assoc] using path
    · have below : Y<P.eval q := lt_of_le_of_ne (le_of_not_gt higher) (reg (r,q) List.mem_cons_self)
      have vr : largestEntry P Y<r := by
        by_contra! ge
        exact below.not_ge (hit ▸ floor _ ge)
      have none : passedJumps P Y ((r,q)::ws)=[] := by
        apply passed_nil
        intro x hx
        rcases List.mem_cons.mp hx with e|tail
        · exact e ▸ below.le
        · have far := next.radii x tail
          exact below.le.trans (floor x.2 (rq.trans (far.1.trans far.2)).le)
      rw [none,List.reverse_nil,List.nil_append]
      exact prev.rise before (rise.mono (Icc_subset_Icc_right vr.le))

/-- The positive-incoming part of Proposition 3.1(ii), with the actual
physical gap and the finite sum over exactly the minima below Y. -/
theorem core_incoming_ordered_folds {P Q : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ T Y : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (profile : ∀ x, Q.eval x=P.eval (σ*x)) (critical : ∀ x>0, Q.derivative.eval x=0 → Q.eval x<T)
    {ws : List (ℝ×ℝ)} (F : FoldChain Q 0 ws) (reg : ∀ j∈ws, Y≠Q.eval j.2) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (prefixAction Q (largestEntry Q Y)-((passedJumps Q Y ws).map (fun j => deletion Q j.1 j.2)).sum)) := by
  have q0 : Q.eval 0=0 := by simpa [zero] using profile 0
  obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl even top side
  have grow : Tendsto Q.eval atTop atTop := by
    rw [funext profile]
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  have v := (largest_entry_spec q0 grow yp).1
  have path := F.path q0 grow yp v.le reg .axis
  simpa only [List.append_nil,List.map_reverse,List.sum_reverse] using
    incoming_retained_rate zero slope deg even top ep side yp yt profile critical path

theorem Octic.SingleWell.foldChain {P : ℝ[X]} {r p q : ℝ} (W : Octic.SingleWell P r p q) :
    FoldChain P 0 [(r,q)] := by
  obtain ⟨rp,inner,fall⟩ := W.radii
  refine .well rp (inner.trans fall) (W.pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right inner.le))
    W.landing.1 ?_ (.tail W.pieces.lastRise.monotoneOn)
  intro x hx
  rcases hx.eq_or_lt with e|rx
  · exact e ▸ W.landing.1.ge
  rcases lt_trichotomy x q with lt|e|gt
  · exact (W.above x (.inl ⟨rx,lt⟩)).le
  · exact e ▸ le_rfl
  · exact (W.above x (.inr gt)).le

end ClassicalLienard

