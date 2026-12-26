module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ExteriorSamples
public import ClassicalLienard.EntranceLists
public import ClassicalLienard.StageTransfer
import all ClassicalLienard.PhysicalGaps

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open private core_incoming_graph from ClassicalLienard.PhysicalGaps

theorem physical_incoming_eq {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η L a σ : ℝ} (ep : 0<η) (lp : 0<L) (rot : a∈Icc (-1:ℝ) 0) (side : σ=1 ∨ σ= -1) (h : ℝ) :
    incomingHit (quadraticCore P η L a) 1 σ (verticalScale η L*h)= -coreIncoming P η L a σ h := by
  obtain ⟨f,F,e⟩ := core_incoming_graph zero slope deg even top ep lp rot side h
  exact (F.incomingHit_eq zero_le_one).trans e

theorem core_coefficients {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jp : 1 < j)
    (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    {η L a : ℝ} (ep : 0<η) (lp : 0<L) (rot : a∈Icc (-1:ℝ) 0) :
    let F := quadraticCore P η L a
    F.natDegree=m ∧ 0<F.leadingCoeff ∧ F.eval 0=0 ∧ |F.derivative.eval 0|<2 ∧
    F.coeff j=verticalScale η L*(P.coeff j*(L⁻¹)^j) := by
  intro F
  have d : F.natDegree=m := (core_degree ep lp a (by omega)).trans degree
  have zp : 0<verticalScale η L := div_pos (sq_pos_of_pos lp) ep
  refine ⟨d,?_,by simp [F,core_eval,zero],?_,?_⟩
  · change 0<(quadraticCore P η L a).coeff F.natDegree
    rw [d,show m=P.natDegree from degree.symm,quadraticCore,tilt_coeff (by omega),coeff_rescaled,coeff_natDegree]
    positivity
  · simp only [F,quadraticCore,tilt,derivative_add,derivative_C_mul_X,eval_add,eval_C,
      derivative_rescaled_eval,zero_div,slope,mul_zero,zero_add]
    exact abs_lt.mpr ⟨by linarith only [rot.1],by linarith only [rot.2]⟩
  · change (quadraticCore P η L a).coeff j=_
    rw [quadraticCore,tilt_coeff (by omega),coeff_rescaled]

/-- Compact upper windows and all incoming changes of the same
iterated core, transferred to one exact-degree exterior family. -/
theorem cycles_from_core_entrances (t : ℕ) {n : ℕ} (hn : 11+2*t≤n) : OpenCycles n (12+7*t) := by
  obtain ⟨S⟩ := core_stages t
  obtain ⟨T,⟨_,_,large⟩,_⟩ := (S.physical_tests.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨L,⟨a,ar,_,upper,inc,dep⟩,lp⟩ := (large.and (eventually_gt_atTop (0:ℝ))).exists
  let P := quadraticCore S.P S.η L a
  let Z := verticalScale S.η L
  have zp : 0<Z := div_pos (sq_pos_of_pos lp) S.parameter
  have pd := S.degree
  have d : S.P.natDegree=8+2*t := by omega
  have deg : 2<S.P.natDegree := by omega
  have ev : Even S.P.natDegree := pd ▸ even_two_mul _
  have rot := Ioo_subset_Icc_self ar
  obtain ⟨dP,cp,zero,focus,coeff⟩ := core_coefficients (j:=7+2*t) d (by omega) (by omega) S.leading S.axis S.slope S.parameter lp rot
  change P.natDegree=8+2*t at dP
  have nz : P.coeff (7+2*t)≠0 := by
    rw [coeff]; exact mul_ne_zero zp.ne' (mul_ne_zero (mul_ne_zero_iff.mp S.highestOdd.ne').2 (pow_ne_zero _ (inv_ne_zero lp.ne')))
  have high (k : ℕ) (above : 7+2*t<k) (odd : Odd k) : P.coeff k=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    obtain ⟨s,eq⟩ := odd
    omega
  let U := fun i : Fin ((8+3*t)+1) => Z*S.upper (i.cast (by omega))
  have us (i : Fin ((8+3*t)+1)) : 0<(1*(-1:ℝ)^i.val)*displacement P (U i) := by
    rw [one_mul]; exact upper (i.cast (by omega))
  let W := Windows.of_samples (P:=P) U (fun _ _ lt => mul_lt_mul_of_pos_left (S.upperMarks.increasing lt) zp)
    (fun i z hz => core_bilateral S.axis S.slope deg ev S.leading S.parameter lp rot ((mul_pos zp (S.upperMarks.positive _)).trans_le hz.1))
    (consecutive_signed us)
  let D := fun y => incomingHit P 1 (-1) y-incomingHit P 1 1 y
  have atLevel (y : ℝ) : D (Z*y)=coreIncoming S.P S.η L a 1 y-coreIncoming S.P S.η L a (-1) y := by
    dsimp only [D]
    rw [physical_incoming_eq S.axis S.slope deg ev S.leading S.parameter lp rot (.inl rfl),
      physical_incoming_eq S.axis S.slope deg ev S.leading S.parameter lp rot (.inr rfl)]
    ring
  let p := fun i : Fin ((4+3*t)+1) => Z*S.incoming (i.cast (by omega))
  let v := fun i : Fin (t+1) => Z*S.depth (i.cast (by omega))
  have ps (i : Fin ((4+3*t)+1)) : 0< -((-1:ℝ)^i.val)*D (p i) := by dsimp only [p]; rw [atLevel]; exact inc _
  have vs (i : Fin (t+1)) : 0< -((-1:ℝ)^i.val)*D (-v i) := by dsimp only [v]; rw [← mul_neg,atLevel]; exact dep _
  obtain ⟨h,order,signs,_⟩ := join_entrances p v D (fun _ => mul_pos zp (S.incomingMarks.positive _))
    (fun _ => mul_pos zp (S.depthMarks.positive _)) (fun _ _ ij => mul_lt_mul_of_pos_left (S.incomingMarks.increasing ij) zp)
    (fun _ _ ij => mul_lt_mul_of_pos_left (S.depthMarks.increasing ij) zp) ps vs
  have diff (i) : incomingHit P 1 (-1) (h i-0)≠incomingHit P 1 1 (h i) := by
    rw [sub_zero]; exact sub_ne_zero.mp (mul_ne_zero_iff.mp (signs i).ne').2
  have flip (i) := consecutive_signed signs i
  have all := Cap.openCycles_of_entrance_windows (P:=P) (g:=1) dP (by omega) (by omega) (.inl rfl)
    ⟨4+t,by omega⟩ (show Odd (7+2*t) from ⟨3+t,by omega⟩) cp nz high zero focus W 0 h order diff
    (fun i => by simpa only [sub_zero] using flip i) (n:=n) (by omega)
  convert all using 1; omega

end ClassicalLienard

