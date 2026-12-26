module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.EvenPower
public import ClassicalLienard.HighEntrance
public import ClassicalLienard.InnerData
import all Mathlib.Basic.Real.Basic

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

private def oddProfile {t : ℕ} (S : CoreStage t) := C (1/2:ℝ)*(S.P-S.M)

private theorem odd_profile_data {t : ℕ} (S : CoreStage t) :
    (oddProfile S).natDegree=7+2*t ∧ (oddProfile S).leadingCoeff=S.P.coeff (7+2*t) ∧
    (oddProfile S).eval 0=0 ∧ (oddProfile S).derivative.eval 0=0 := by
  have eq : S.M=rescaled S.P (-1) 1 := by
    apply Polynomial.funext; intro x; rw [S.reflect,eval_rescaled,div_neg,div_one,one_mul]
  have mz : S.M.eval 0=0 := by simpa using (S.reflect 0).trans S.axis
  have ms : S.M.derivative.eval 0=0 := by rw [eq,derivative_rescaled_eval]; simp [S.slope]
  have coeff (i : ℕ) : S.M.coeff i=S.P.coeff i*(-1:ℝ)^i := by rw [eq,coeff_rescaled]; simp
  have odd : Odd (7+2*t) := ⟨3+t,by omega⟩
  have aj : (oddProfile S).coeff (7+2*t)=S.P.coeff (7+2*t) := by
    rw [oddProfile,coeff_C_mul,coeff_sub,coeff,odd.neg_one_pow]; ring
  have deg : (oddProfile S).natDegree=7+2*t := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (aj ▸ (mul_ne_zero_iff.mp S.highestOdd.ne').2)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [oddProfile,coeff_C_mul,coeff_sub,coeff]
    have d := S.degree
    by_cases atTop : k=2*(4+t)
    · rw [atTop,(even_two_mul (4+t)).neg_one_pow]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show S.P.natDegree<k by omega)]; ring
  exact ⟨deg,by rw [leadingCoeff,deg,aj],by simp [oddProfile,S.axis,mz],by simp [oddProfile,S.slope,ms]⟩

private theorem addPower_slope (P : ℝ[X]) {k : ℕ} (kp : 1<k) (u : ℝ) :
    (addPower P k u).derivative.eval 0=P.derivative.eval 0 := by
  simp [addPower,derivative_pow,zero_pow (by omega : k-1≠0)]

/-- Insert the small even monomial ahead of the physical dilation.
The two far positive tests come from the same ordinate of both
perturbed radial profiles. -/
theorem even_inner_data (t : ℕ) : Nonempty (InnerData (10+2*t) (7+2*t) ((9+3*t)+1) ((5+3*t)+t) t) := by
  obtain ⟨S⟩ := core_stages t
  let k := 2*(5+t)
  let β := (-1:ℝ)^t
  have pd := S.degree
  have md := S.leftDegree
  have kp : 1<k := by dsimp [k]; omega
  have old : S.P.natDegree<k := by dsimp [k]; omega
  have oldM : S.M.natDegree<k := by dsimp [k]; omega
  have cm := S.same ▸ S.leading
  have mz : S.M.eval 0=0 := by simpa only [neg_zero,S.axis] using S.reflect 0
  have pf (x : ℝ) : 0≤S.P.eval x := (eq_or_ne x 0).elim (fun e => e ▸ S.axis.ge) (fun ne => (S.positive x ne).le)
  have pos := S.upperMarks.even_power (k:=k) pd md (by omega) (by omega) S.leading cm S.axis mz
  have inc := S.incomingMarks.even_power (k:=k) pd md (by omega) (by omega) S.leading cm S.axis mz
  have neg := S.depthMarks.even_power (k:=k) pd md (by omega) S.leading cm (fun r _ => pf r) (fun r _ => (S.reflect r) ▸ pf (-r))
  obtain ⟨u,hU,hI,hN,up⟩ := (pos.and (inc.and (neg.and self_mem_nhdsWithin))).exists
  have up' : 0<u := up
  let U := addPower S.P k u
  let V := addPower S.M k u
  let O := oddProfile S
  let E := U-O
  obtain ⟨od,oc,oz,os⟩ := odd_profile_data S
  obtain ⟨ud,uc⟩ := addPower_degree old up'
  obtain ⟨vd,_⟩ := addPower_degree oldM up'
  have jK : 7+2*t<k := by dsimp only [k]; omega
  have lower : O.natDegree<U.natDegree := by change (oddProfile S).natDegree < (addPower S.P k u).natDegree; omega
  have ed : E.natDegree=k := (natDegree_sub_eq_left_of_natDegree_lt lower).trans ud
  have ec : 0<E.leadingCoeff := by
    change 0<(U-O).leadingCoeff
    rw [sub_eq_add_neg,leadingCoeff_add_of_degree_lt' (by simpa using degree_lt_degree lower)]
    exact uc ▸ up'
  have uz : U.eval 0=0 := by simp [U,S.axis,zero_pow (by omega : k≠0)]
  have us : U.derivative.eval 0=0 := (addPower_slope S.P kp u).trans S.slope
  have e0 : E.eval 0=0 := by simp only [E,eval_sub,uz,show O.eval 0=0 from oz,sub_zero]
  have es : E.derivative.eval 0=0 := by simp only [E,derivative_sub,eval_sub,us,show O.derivative.eval 0=0 from os,sub_zero]
  have evenK : Even k := even_two_mul _
  have refl (x : ℝ) : V.eval x=U.eval (-x) := by simp only [V,U,addPower_eval,S.reflect,evenK.neg_pow]
  have plus : E+O=U := sub_add_cancel .. 
  have minus : E-O=V := by
    apply Polynomial.funext; intro x
    simp only [E,U,V,O,oddProfile,eval_sub,eval_mul,eval_C,addPower_eval]; ring
  have top : 0<β*O.leadingCoeff := oc ▸ S.highestOdd
  obtain ⟨A,aHigh⟩ := (Set.finite_range S.upper).bddAbove
  obtain ⟨B,bHigh⟩ := (Set.finite_range S.incoming).bddAbove
  obtain ⟨H,hH,hp,cr,cl,mk⟩ := high_cost_pair (C:=O) ed od (by dsimp only [k]; omega) (by omega) ec
    (fun e => top.ne' (by simp [e])) es os e0 oz top (max A B)
  simp only [plus,minus] at cr cl mk
  have alt (a : ℕ) (oa : Odd a) : (-1:ℝ)^(a+3*t)= -β := by rw [pow_add,oa.neg_one_pow,pow_mul]; norm_num [β]
  have upr := hU.add_far (fun i => (aHigh (mem_range_self i)).trans_lt ((le_max_left A B).trans_lt hH)) hp cr cl
    (by rw [alt 9 (by decide)]; exact mk false)
  have inr := hI.add_far (fun i => (bHigh (mem_range_self i)).trans_lt ((le_max_right A B).trans_lt hH)) hp cr cl
    (by rw [alt 5 (by decide)]; exact mk true)
  let F : MarkedProfile ((9+3*t)+1) ((5+3*t)+1) (1+t) := {
    P:=U, M:=V, η:=S.η, parameter:=S.parameter
    germ:=S.germ.add_even_power (by omega : 1<5+t) u, reflect:=refl, axis:=uz, slope:=us
    degree:=ud ▸ (by dsimp only [k]; omega), leftDegree:=vd ▸ (by dsimp only [k]; omega)
    even:=ud ▸ evenK, leading:=uc ▸ up'
    positive:=fun x ne => by rw [show U.eval x=S.P.eval x+u*x^k from addPower_eval ..]; exact add_pos_of_pos_of_nonneg (S.positive x ne) (mul_nonneg up'.le (evenK.pow_nonneg x))
    upper:=_,incoming:=_,depth:=S.depth,upperMarks:=upr,incomingMarks:=inr,depthMarks:=hN }
  have aj (i : ℕ) (ne : k≠i) : F.P.coeff i=S.P.coeff i := by
    change (addPower S.P k u).coeff i=_
    rw [addPower,C_mul_X_pow_eq_monomial,coeff_add,coeff_monomial_apply,ite_eq_right ne,add_zero]
  apply F.inner_data (a:=5+3*t) (by change U.natDegree=10+2*t; change U.natDegree=k at ud; dsimp only [k] at ud; omega) (by omega)
    (by rw [aj _ jK.ne']; exact S.highestOdd) _ rfl (by omega)
  intro i hi oi
  have ne : k≠i := by obtain ⟨s,si⟩ := oi; dsimp only [k]; omega
  rw [aj i ne]; apply coeff_eq_zero_of_natDegree_lt
  obtain ⟨a,eq⟩ := oi; omega

end ClassicalLienard

