module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ExteriorSamples
public import ClassicalLienard.EntranceLists

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 650000

/-- The complete outer transfer when the final incoming sign is
opposite the direct sign. The compact windows and all exterior
brackets are on the same polynomial at each chosen radius. -/
theorem cap_transfer {P : ℝ[X]} {m j g q r : ℕ} (degree : P.natDegree=m) (gm : 6 ≤ m) (exps : m=j+g)
    (gap : g=1 ∨ g=3) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (U : Windows P q) (Δ : ℝ) (y : Fin (r+1) → ℝ) (order : StrictAnti y)
    (different : ∀ i, incomingHit P 1 (-1) (y i-Δ)≠incomingHit P 1 1 (y i))
    (flip : ∀ i : Fin r, (incomingHit P 1 (-1) (y i.castSucc-Δ)-incomingHit P 1 1 (y i.castSucc))*
      (incomingHit P 1 (-1) (y i.succ-Δ)-incomingHit P 1 1 (y i.succ))<0)
    (last : (incomingHit P 1 (-1) (y (Fin.last r)-Δ)-incomingHit P 1 1 (y (Fin.last r)))*(P.coeff j*(2-(g:ℝ)))<0) :
    MatchedCapBrackets m j q (r+1) := by
  obtain ⟨K,kb⟩ := (Set.finite_range U.hi).bddAbove
  obtain ⟨M,_,w,bound,events⟩ := full_exterior_samples degree gm exps gap even jo cp nz high zero focus Δ K y order different
  refine ⟨P,zero,degree,cp,nz,high,U,fun R => (w R).1,fun R => (w R).2,M,
    bound.mono (fun R hw => ⟨abs_le.mpr hw.1,abs_le.mpr hw.2⟩),?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [events] with R data
  let W := exterior P m j P.leadingCoeff (P.coeff j) R (w R).1 (w R).2
  obtain ⟨h,H,ln,inc,marks,strip,closed,d,hd,sd⟩ := data
  have within (i j : Fin (r+1)) (z : ℝ) (hz : z∈Icc (h i) (h j)) :=
    strip z ⟨(marks i).1.trans_le hz.1,hz.2.trans (marks j).2.2.1.le⟩
  let V := Windows.of_samples (P:=W) h inc (fun i => within i.castSucc i.succ) (fun i =>
    alternating_cross (marks i.castSucc).2.2.2 (marks i.succ).2.2.2 (flip i))
  let i := Fin.last r
  have onLast (z : ℝ) (hz : z∈Icc (h i) d) := strip z ⟨(marks i).1.trans_le hz.1,hz.2.trans hd.2.le⟩
  let lastW : Windows W 1 :=
    { lo := fun _ => h i
      hi := fun _ => d
      span := fun _ => hd.1.le
      ordered := fun i j lt => by omega
      flights := fun _ => onLast
      signs := fun _ => alternating_cross (marks i).2.2.2 sd last }
  let brackets := V.append lastW (fun k _ => inc.monotone (Fin.le_last k.succ))
  let close : ClosingWindow W :=
    { lo := d
      hi := H
      span := hd.2
      flights := fun z hz => strip z ⟨((marks i).1.trans hd.1).trans_le hz.1,hz.2⟩
      strict := (mul_ne_zero_iff.mp sd.ne').2
      closed := closed }
  refine ⟨ln,brackets,close,?_,?_,?_⟩
  · intro v
    have below := kb (mem_range_self v)
    exact Fin.addCases (fun k => by simpa only [brackets,Windows.append,Fin.append_left,V,Windows.of_samples] using below.trans (marks k.castSucc).2.1.le)
      (fun k => by simpa only [brackets,Windows.append,Fin.append_right,lastW] using below.trans (marks i).2.1.le)
  · intro v; exact (kb (mem_range_self v)).trans ((marks i).2.1.trans hd.1).le
  · exact Fin.addCases (fun k => by simpa only [brackets,Windows.append,Fin.append_left,close,V,Windows.of_samples] using
      (inc.monotone (Fin.le_last k.succ)).trans hd.1.le) (fun k => by simp [brackets,Windows.append,lastW,close])

end ClassicalLienard.Cap

