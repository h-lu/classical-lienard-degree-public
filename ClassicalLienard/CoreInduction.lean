module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MarkLists

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- One common profile and all three finite lists after t insertions.
The mirror represents the same physical polynomial on the left. -/
structure CoreStage (t : ℕ) where
  P : ℝ[X]
  M : ℝ[X]
  η : ℝ
  parameter : 0<η
  germ : CoreGerm P η
  reflect : ∀ x, M.eval x=P.eval (-x)
  axis : P.eval 0=0
  slope : P.derivative.eval 0=0
  quadratic : 0<P.coeff 2
  degree : P.natDegree=2*(4+t)
  leftDegree : M.natDegree=2*(4+t)
  leading : 0<P.leadingCoeff
  same : M.leadingCoeff=P.leadingCoeff
  highestOdd : 0<(-1:ℝ)^t*P.coeff (7+2*t)
  positive : ∀ x : ℝ, x≠0 → 0<P.eval x
  upper : Fin (9+3*t) → ℝ
  incoming : Fin (5+3*t) → ℝ
  depth : Fin (1+t) → ℝ
  upperMarks : PositiveMarks P M false upper
  incomingMarks : PositiveMarks P M true incoming
  depthMarks : NegativeMarks P M depth

theorem CoreStage.step {t : ℕ} (S : CoreStage t) : Nonempty (CoreStage (t+1)) := by
  let P := S.P
  let M := S.M
  let m := 2*(4+t)
  let β := (-1:ℝ)^t
  let c := P.leadingCoeff
  have pd : P.natDegree=m := S.degree
  have md : M.natDegree=m := S.leftDegree
  have hm : 2 < m := by dsimp [m]; omega
  have even : Even m := even_two_mul _
  have ep : Even P.natDegree := pd ▸ even
  obtain ⟨a,ah,⟨W⟩⟩ := Well.retained_action_reversal (d:=4+t) (by omega)
  have unit : β=1 ∨ β= -1 := neg_one_pow_eq_or .. 
  have sp : -β*a=a ∨ -β*a= -a := by rcases unit with h|h <;> simp [h]
  have sm : β*a=a ∨ β*a= -a := by rcases unit with h|h <;> simp [h]
  have mz : M.eval 0=0 := (S.reflect 0).trans (by simpa using S.axis)
  have profile (x : ℝ) : M.eval x=P.eval (-1*x) := by simpa using S.reflect x
  have ms : M.derivative.eval 0=0 := by
    have der := (M.hasDerivAt 0).unique (show HasDerivAt M.eval ((-1)*P.derivative.eval ((-1)*0)) 0 from by
      rw [funext profile]
      convert! (P.hasDerivAt ((-1)*0)).comp 0 ((hasDerivAt_id (𝕜:=ℝ) 0).const_mul (-1)) using 1; ring)
    simpa using der.trans (by simp [P,S.slope])
  obtain ⟨k,kp,floor⟩ := quadratic_minorant S.axis S.slope S.quadratic S.positive (show 2≤P.natDegree by rw [pd]; exact hm.le) ep S.leading
  have leftFloor (z : ℝ) : k*z^2≤M.eval z := by rw [S.reflect]; simpa only [neg_sq] using floor (-z)
  have up := Well.insert_positive pd hm.le S.leading ah.1 ah.2 sp kp (fun z _ => floor z)
  have down := Well.insert_positive md hm.le (S.same ▸ S.leading) ah.1 ah.2 sm kp (fun z _ => leftFloor z)
  rw [S.same] at down
  have signs (n : ℕ) (odd : Odd n) : (-1:ℝ)^(n+3*t)= -β := by
    rw [pow_add,odd.neg_one_pow,pow_mul]
    norm_num [β]
  have u := S.upperMarks.insertWell pd md hm S.leading S.same S.axis mz S.slope ms ah.1 ah.2 unit W (signs 9 (by decide))
  have i := S.incomingMarks.insertWell pd md hm S.leading S.same S.axis mz S.slope ms ah.1 ah.2 unit W (signs 5 (by decide))
  have d := S.depthMarks.insertWell pd md hm S.leading S.same
    (fun z _ => (mul_nonneg kp.le (sq_nonneg z)).trans (floor z))
    (fun z _ => (mul_nonneg kp.le (sq_nonneg z)).trans (leftFloor z)) ah.1 ah.2 unit (by simp [β,pow_add])
  obtain ⟨R,hU,hI,hN,goodP,goodM,rp⟩ := (u.and (i.and (d.and (up.and (down.and (eventually_gt_atTop (0:ℝ))))))).exists
  let U := Well.insert P m c (-β*a) R
  let V := Well.insert M m c (β*a) R
  have reflect (x : ℝ) : V.eval x=U.eval (-x) := by
    simpa only [V,U,M,P,neg_mul,neg_neg] using Well.insert_reflected even S.reflect c (-β*a) R x
  obtain ⟨ud,uc⟩ := Well.insert_degree pd S.leading rp (-β*a)
  obtain ⟨vd,vc⟩ := Well.insert_degree md S.leading rp (β*a)
  have oddPart : U.coeff (m+1)=(-β*a)*c/R := by
    simp only [U,Well.insert,coeff_add,coeff_eq_zero_of_natDegree_lt (show P.natDegree < m+1 by omega),
      coeff_monomial_same,coeff_monomial_apply,ite_eq_right (show ¬ m+2=m+1 by omega),zero_add,add_zero]
  have newOdd : 0<(-1:ℝ)^(t+1)*U.coeff (7+2*(t+1)) := by
    rw [show 7+2*(t+1)=m+1 by dsimp [m]; omega,oddPart,pow_succ]
    change 0<β*(-1)*((-β*a)*c/R)
    have sq : β^2=1 := by rcases unit with e|e <;> rw [e] <;> norm_num
    calc
      0<a*c/R := div_pos (mul_pos ah.1 S.leading) rp
      _=β*(-1)*((-β*a)*c/R) := by linear_combination -(a*c/R)*(sq)
  have zero : U.eval 0=0 := by simp [U,Well.insert_eval,zero_pow (by omega : m≠0),P,S.axis]
  have slope : U.derivative.eval 0=0 := by
    have id := Well.insertionFamily_inv P m c (-β*a) R
    have eq := Well.insertionWeight_spec (by omega : 1 ≤ m)
      (fun x => show x*P.derivative.divX.eval x=P.derivative.eval x by rw [divX_eval_sub_axis,S.slope,sub_zero]) c (-β*a) R⁻¹ 0
    rw [zero_mul,id] at eq
    exact eq.symm
  have quad : 0<U.coeff 2 := by
    simpa only [U,Well.insert,coeff_add,coeff_monomial_apply,ite_eq_right (by omega : ¬ m+1=2),
      ite_eq_right (by omega : ¬ m+2=2),add_zero] using S.quadratic
  have pos (x : ℝ) (xn : x≠0) : 0<U.eval x := by
    rcases lt_or_gt_of_ne xn with neg|plus
    · have h : 0<V.eval (-x) := goodM (-x) (neg_pos.mpr neg)
      rwa [reflect,neg_neg] at h
    · exact goodP x plus
  obtain ⟨ys,Ymarks⟩ : ∃ ys : Fin (9+3*(t+1)) → ℝ, PositiveMarks U V false ys := by
    rw [show 9+3*(t+1)=(9+3*t)+3 by omega]; exact ⟨_,hU⟩
  obtain ⟨is,Imarks⟩ : ∃ is : Fin (5+3*(t+1)) → ℝ, PositiveMarks U V true is := by
    rw [show 5+3*(t+1)=(5+3*t)+3 by omega]; exact ⟨_,hI⟩
  obtain ⟨ws,Wmarks⟩ : ∃ ws : Fin (1+(t+1)) → ℝ, NegativeMarks U V ws := by
    rw [show 1+(t+1)=(1+t)+1 by omega]; exact ⟨_,hN⟩
  exact ⟨{
    P:=U, M:=V, η:=S.η, parameter:=S.parameter
    germ:=S.germ.insertWell (by omega : 2≤4+t) c (-β*a) R
    reflect:=reflect, axis:=zero, slope:=slope, quadratic:=quad
    degree:=ud.trans (by dsimp [m]; omega), leftDegree:=vd.trans (by dsimp [m]; omega)
    leading:=by change 0<(Well.insert P m c (-β*a) R).leadingCoeff; rw [uc]; exact div_pos S.leading (sq_pos_of_pos rp)
    same:=vc.trans uc.symm, highestOdd:=newOdd, positive:=pos
    upper:=ys, incoming:=is, depth:=ws, upperMarks:=Ymarks, incomingMarks:=Imarks, depthMarks:=Wmarks }⟩

end ClassicalLienard

