module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.DirectSign
public import ClassicalLienard.SeedReference
public import ClassicalLienard.FinalReference

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit levelLaunch
set_option maxHeartbeats 800000

/-- Actual exterior return data on one coefficient path: all finite
entrance signs, the common closed reference and the entire return strip. -/
theorem full_exterior_samples {P : ℝ[X]} {m j g : ℕ} (degree : P.natDegree=m) (gm : 6 ≤ m) (exps : m=j+g)
    (gap : g=1 ∨ g=3) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (Δ K : ℝ) {r : ℕ} (y : Fin (r+1) → ℝ) (order : StrictAnti y)
    (different : ∀ i, incomingHit P 1 (-1) (y i-Δ)≠incomingHit P 1 1 (y i)) :
    ∃ M>0, ∃ w : ℝ → ℝ×ℝ, (∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M) ∧ ∀ᶠ R in atTop,
      let W := exterior P m j P.leadingCoeff (P.coeff j) R (w R).1 (w R).2
      ∃ h : Fin (r+1) → ℝ, ∃ H : ℝ, (w R).1≠0 ∧ StrictMono h ∧
        (∀ i, 0<h i ∧ K<h i ∧ h i<H ∧
          0<(incomingHit P 1 (-1) (y i-Δ)-incomingHit P 1 1 (y i))*displacement W (h i)) ∧
        (∀ z∈Ioc 0 H, Bilateral W z) ∧ displacement W H=0 ∧
        ∃ d∈Ioo (h (Fin.last r)) H, 0<(P.coeff j*(2-(g:ℝ)))*displacement W d := by
  let b := P.coeff j
  let D := (crest_cuts (m:=m) (H:=1) (by omega) cp zero_lt_one).some
  obtain ⟨v,u,_,vp,vu,_,target,all⟩ := matched_controls degree gm exps gap even jo cp nz high zero focus Δ zero_lt_one D
  obtain ⟨M,mp,e,ep,w,ready⟩ := all 1 zero_lt_one
  have boxed := ready.mono (fun R h => h.1)
  have refs := ready.mono (fun R h => h.2.2.2.2.2.1)
  have matches' := ready.mono (fun R h => h.2.2.2.2.2.2)
  have jm : j < m := by rcases gap with rfl|rfl <;> omega
  have margin := ready.mono (fun R h => h.2.2.2.2.1)
  have direct := direct_sample degree (by omega) jm (by rcases gap with rfl|rfl <;> omega) even jo cp nz high zero focus
    M (b*(2-(g:ℝ))) (y (Fin.last r)) D (vp.trans vu) target ep boxed margin refs
  let launch := fun R z => R^m*levelLaunch P m j b 1 R D.left D.right (w R) z
  let ref := fun R => R^m*referenceHeight P m j b R 1 1 (w R)
  have data := matched_entrance_tests degree (by omega) jm even cp zero focus b M Δ zero_lt_one D boxed refs matches' y order different
  have escapes (i : Fin (r+1)) := levelLaunch_escapes degree (by omega) jm even cp zero focus b M |y i| 1 (.inl rfl) zero_lt_one D K
  have marks (i : Fin (r+1)) := selected_physical_mark degree (by omega) jm even cp zero focus b M |y i| 1 (.inl rfl) zero_lt_one D
  have strip {σ : ℝ} (side : σ=1 ∨ σ= -1) := full_reference_strip degree (by omega) jm even cp zero focus b M σ side zero_lt_one D
  refine ⟨M,mp,w,boxed,?_⟩
  filter_upwards [ready,data,eventually_all.mpr escapes,eventually_all.mpr marks,strip (.inl rfl),strip (.inr rfl),direct] with R verified tests large shoot p n extra
  let W := exterior P m j P.leadingCoeff b R (w R).1 (w R).2
  have hw := verified.1
  have heq := verified.2.2.2.2.2.1
  have pos := p (w R) hw
  have neg := n (w R) hw
  rw [← heq] at neg
  refine ⟨fun i => launch R (y i),ref R,verified.2.2.2.1,tests.1,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨_,_,S,_,hit,refS⟩ := shoot i (w R) hw (y i) le_rfl
    exact ⟨S.flight.upper_pos.trans_eq hit,large i (w R) hw (y i) le_rfl,
      (hit.symm.trans_lt S.upper_lt).trans_eq refS,tests.2 i⟩
  · intro h hh σ hs
    rcases hs with eq|eq
    · exact eq ▸ pos.2 h hh
    · change σ= -1 at eq; exact eq ▸ neg.2 h hh
  · exact sub_eq_zero.mpr ((lowerHit_eq neg.1.some).trans (lowerHit_eq pos.1.some).symm)

  · obtain ⟨d,hd,late,positive⟩ := extra
    exact ⟨d,⟨late,hd.2⟩,positive⟩

theorem exterior_samples {P : ℝ[X]} {m j g : ℕ} (degree : P.natDegree=m) (gm : 6 ≤ m) (exps : m=j+g)
    (gap : g=1 ∨ g=3) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (Δ K : ℝ) {r : ℕ} (y : Fin (r+1) → ℝ) (order : StrictAnti y)
    (different : ∀ i, incomingHit P 1 (-1) (y i-Δ)≠incomingHit P 1 1 (y i)) :
    ∃ M>0, ∃ w : ℝ → ℝ×ℝ, (∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M) ∧ ∀ᶠ R in atTop,
      let W := exterior P m j P.leadingCoeff (P.coeff j) R (w R).1 (w R).2
      ∃ h : Fin (r+1) → ℝ, ∃ H : ℝ, (w R).1≠0 ∧ StrictMono h ∧
        (∀ i, 0<h i ∧ K<h i ∧ h i<H ∧
          0<(incomingHit P 1 (-1) (y i-Δ)-incomingHit P 1 1 (y i))*displacement W (h i)) ∧
        (∀ z∈Ioc 0 H, Bilateral W z) ∧ displacement W H=0 := by
  obtain ⟨M,mp,w,box,events⟩ := full_exterior_samples degree gm exps gap even jo cp nz high zero focus Δ K y order different
  refine ⟨M,mp,w,box,?_⟩
  filter_upwards [events] with R all
  obtain ⟨h,H,ln,inc,test,strip,closed,_⟩ := all
  exact ⟨h,H,ln,inc,test,strip,closed⟩

/-- Entrance changes alone give disjoint new windows beyond the old
compact windows. This conclusion is usable at every higher exact degree. -/
theorem openCycles_of_entrance_windows {P : ℝ[X]} {m j g q r n : ℕ} (degree : P.natDegree=m) (gm : 6 ≤ m) (exps : m=j+g)
    (gap : g=1 ∨ g=3) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (U : Windows P q) (Δ : ℝ) (y : Fin (r+1) → ℝ) (order : StrictAnti y)
    (different : ∀ i, incomingHit P 1 (-1) (y i-Δ)≠incomingHit P 1 1 (y i))
    (flip : ∀ i : Fin r,
      (incomingHit P 1 (-1) (y i.castSucc-Δ)-incomingHit P 1 1 (y i.castSucc))*
      (incomingHit P 1 (-1) (y i.succ-Δ)-incomingHit P 1 1 (y i.succ))<0)
    (deg : max (m+2) (j+4)≤n) : OpenCycles n (q+r) := by
  obtain ⟨K,kb⟩ := (Set.finite_range U.hi).bddAbove
  obtain ⟨M,_,w,bound,samples⟩ := exterior_samples degree gm exps gap even jo cp nz high zero focus Δ K y order different
  have box := bound.mono (fun R hw => And.intro (abs_le.mpr hw.1) (abs_le.mpr hw.2))
  have keep := exterior_preserves_windows (j:=j) (b:=P.coeff j) (c:=P.leadingCoeff) U zero degree box
  obtain ⟨R,data,⟨U',_,hi⟩,rp⟩ := (samples.and (keep.and (eventually_gt_atTop (0:ℝ)))).exists
  let W := exterior P m j P.leadingCoeff (P.coeff j) R (w R).1 (w R).2
  obtain ⟨h,H,ln,inc,marks,strip,_⟩ := data
  let C := Windows.of_samples (P:=W) h inc
    (fun i z hz => strip z ⟨(marks i.castSucc).1.trans_le hz.1,hz.2.trans (marks i.succ).2.2.1.le⟩) (fun i => by
      have both := mul_pos (marks i.castSucc).2.2.2 (marks i.succ).2.2.2
      rw [mul_mul_mul_comm] at both
      exact (mul_pos_iff.mp both).resolve_left (fun e => (flip i).not_gt e.1) |>.2)
  have scale := exterior_degree (b:=P.coeff j) (θ:=(w R).2) degree gm (by rcases gap with rfl|rfl; exact .inl exps; exact .inr exps) cp rp ln
  apply (U'.append C (fun i j => (hi ▸ kb (mem_range_self i)).trans (marks j.castSucc).2.1.le)).openCycles_of_degree_le
    (by simpa only [W,exterior_zero] using zero) (by omega) (scale.2.le.trans deg)

end ClassicalLienard.Cap

