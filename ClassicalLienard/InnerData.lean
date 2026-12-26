module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreEntrance
public import ClassicalLienard.InductiveCycles
public import ClassicalLienard.IncomingTilt
import all Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] incomingHit field lowerHit
set_option maxHeartbeats 850000

def entranceDifference (P : ℝ[X]) (Δ y : ℝ) : ℝ := incomingHit P 1 (-1) (y-Δ)-incomingHit P 1 1 y

structure InnerData (m j q r d : ℕ) where
  P : ℝ[X]
  degree : P.natDegree=m
  leading : 0<P.leadingCoeff
  oddTop : 0<(-1:ℝ)^d*P.coeff j
  high : ∀ k, j < k → Odd k → P.coeff k=0
  zero : P.eval 0=0
  focus : |P.derivative.eval 0|<2
  windows : Windows P q
  y : Fin (r+1) → ℝ
  order : StrictAnti y
  different : ∀ i, entranceDifference P 0 (y i)≠0
  flip : ∀ i : Fin r, entranceDifference P 0 (y i.castSucc)*entranceDifference P 0 (y i.succ)<0
  last : 0< -((-1:ℝ)^d)*entranceDifference P 0 (y (Fin.last r))

/-- Detune the closed core reference on the required side while keeping
both incoming lists at strict sign. All data concern this same field. -/
theorem MarkedProfile.inner_data {m j q a d ni nd : ℕ} (S : MarkedProfile q ni nd)
    (deg : S.P.natDegree=m) (jp : 1 < j) (top : 0<(-1:ℝ)^d*S.P.coeff j)
    (high : ∀ k, j < k → Odd k → S.P.coeff k=0) (pi : a+1=ni) (di : d+1=nd) :
    Nonempty (InnerData m j q (a+d) d) := by
  obtain ⟨T,⟨ut,_,large⟩,tp⟩ := (S.physical_tests.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨L,⟨b,bh,closed,upper,plus,minus⟩,lp⟩ := (large.and (eventually_gt_atTop (0:ℝ))).exists
  let F := fun v => quadraticCore S.P S.η L v
  let Z := verticalScale S.η L
  have zp : 0<Z := div_pos (sq_pos_of_pos lp) S.parameter
  have rot := Ioo_subset_Icc_self bh
  have degM := S.degree.trans_eq deg
  have coeff {v : ℝ} (rot : v∈Icc (-1:ℝ) 0) := core_coefficients deg degM jp S.leading S.axis S.slope S.parameter lp rot
  obtain ⟨dF,cp,zero,focus,_⟩ := coeff rot
  have gm : 2<(F b).natDegree := dF ▸ degM
  have ev : Even (F b).natDegree := dF ▸ deg ▸ S.even
  let p := fun i : Fin (a+1) => Z*S.incoming (i.cast pi)
  let v := fun i : Fin (d+1) => Z*S.depth (i.cast di)
  have eq (y : ℝ) : entranceDifference (F b) 0 (Z*y)=coreIncoming S.P S.η L b 1 y-coreIncoming S.P S.η L b (-1) y := by
    simp only [entranceDifference,sub_zero,F]
    rw [physical_incoming_eq S.axis S.slope S.degree S.even S.leading S.parameter lp rot (.inl rfl),
      physical_incoming_eq S.axis S.slope S.degree S.even S.leading S.parameter lp rot (.inr rfl)]
    ring
  have sp (i : Fin (a+1)) : 0< -((-1:ℝ)^i.val)*entranceDifference (F b) 0 (p i) := by
    dsimp only [p]; rw [eq]; exact plus _
  have sv (i : Fin (d+1)) : 0< -((-1:ℝ)^i.val)*entranceDifference (F b) 0 (-v i) := by
    dsimp only [v]; rw [← mul_neg,eq]; exact minus _
  obtain ⟨h,order,signs,last⟩ := join_entrances p v (entranceDifference (F b) 0)
    (fun i => mul_pos zp (S.incomingMarks.positive _)) (fun i => mul_pos zp (S.depthMarks.positive _))
    (fun _ _ ij => mul_lt_mul_of_pos_left (S.incomingMarks.increasing ij) zp)
    (fun _ _ ij => mul_lt_mul_of_pos_left (S.depthMarks.increasing ij) zp) sp sv
  have ls : 0< -((-1:ℝ)^d)*entranceDifference (F b) 0 (h (Fin.last (a+d))) := by rw [last]; exact sv _
  let c := -((-1:ℝ)^a)
  let care := fun z => (∀ i, 0<(c*(-1:ℝ)^i.val)*entranceDifference (F z) 0 (h i)) ∧
    0< -((-1:ℝ)^d)*entranceDifference (F z) 0 (h (Fin.last (a+d)))
  have delta : Tendsto (fun x : ℝ => x-b) (𝓝 b) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 b)).sub_const b
  have near (i : Fin ((a+d)+1)) : Tendsto (fun z => entranceDifference (F z) 0 (h i)) (𝓝 b) (𝓝 (entranceDifference (F b) 0 (h i))) := by
    have lim {σ : ℝ} (side : σ=1 ∨ σ= -1) := (incomingHit_tilt (P:=F b) zero focus gm ev cp side (h i)).comp delta
    have exactF (x : ℝ) : tilt (F b) (x-b)=F x := by simp [F,quadraticCore,tilt,sub_mul]
    simpa only [Function.comp_apply,exactF,entranceDifference,sub_zero] using (lim (.inr rfl)).sub (lim (.inl rfl))
  have save : ∀ᶠ x in 𝓝 b, care x := (eventually_all.mpr (fun i => ((near i).const_mul (c*(-1:ℝ)^i.val)).eventually_const_lt (signs i))).and
    (((near (Fin.last (a+d))).const_mul (-((-1:ℝ)^d))).eventually_const_lt ls)
  obtain ⟨z,zi,⟨hs,hl⟩,⟨W⟩⟩ := core_windows_retaining S.axis S.slope S.degree S.even S.leading S.parameter lp bh tp
    S.upper S.upperMarks.positive S.upperMarks.increasing ut closed upper care save
  obtain ⟨dz,lead,axis,foc,atj⟩ := coeff (Ioo_subset_Icc_self zi)
  refine ⟨⟨F z,dz,lead,?_,?_,axis,foc,W,h,order,
    fun i => (mul_ne_zero_iff.mp (hs i).ne').2,consecutive_signed hs,hl⟩⟩
  · change 0<(-1:ℝ)^d*(quadraticCore S.P S.η L z).coeff j
    rw [atj,show (-1:ℝ)^d*(verticalScale S.η L*(S.P.coeff j*(L⁻¹)^j))=Z*(((-1:ℝ)^d*S.P.coeff j)*(L⁻¹)^j) by dsimp only [Z]; ring]
    exact mul_pos zp (mul_pos top (pow_pos (inv_pos.mpr lp) j))
  · intro k above ko
    simp only [F,quadraticCore,tilt_coeff (by omega : k≠1),coeff_rescaled,high k above ko,zero_mul,mul_zero]

end ClassicalLienard

