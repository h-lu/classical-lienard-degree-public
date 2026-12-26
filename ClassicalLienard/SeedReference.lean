module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.BalancedSeed
public import ClassicalLienard.CoreReference
public import ClassicalLienard.WellInsertion

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- The two-degree well insertion preserves the physical quadratic germ.
The same formula allows a pure even extension by taking the odd coefficient zero. -/
def CoreGerm.extend {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) {d : ℕ} (hd : 2≤d) (b c : ℝ) :
    CoreGerm (P+C b*X^(2*d+1)+C c*X^(2*d+2)) η where
  evenPart := G.evenPart+C c*X^(d+1)
  oddFactor := G.oddFactor+C b*X^(2*d-2)
  axis := by simp [G.axis]
  slope := by simp [derivative_pow,G.slope,zero_pow (by omega : d≠0)]
  cubic := by simpa [zero_pow (by omega : 2*d-2≠0)] using G.cubic
  sides := by
    intro s side r rn
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,G.sides s side r rn]
    have evenPow : (s*r)^(2*d)=r^(2*d) := by
      rcases side with rfl|rfl
      · simp
      · rw [pow_mul,pow_mul]; simp
    have e : r^3*r^(2*d-2)=r^(2*d+1) := by rw [← pow_add]; congr 1; omega
    have f : (r^2)^(d+1)=r^(2*d+2) := by rw [← pow_mul]; congr 1
    have unit : s*s=1 := by rcases side with rfl|rfl <;> norm_num
    rw [f,show (s*r)^(2*d+2)=(s*r)^(2*d)*(s*r)^2 from pow_add ..,pow_succ (s*r) (2*d),evenPow]
    linear_combination -s*b*e+(c*r^(2*d)*r^2)*(by linear_combination unit : s^2=1)

def CoreGerm.insertWell {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) {d : ℕ} (hd : 2≤d) (c s Q : ℝ) :
    CoreGerm (Well.insert P (2*d) c s Q) η := by
  simpa only [Well.insert,C_mul_X_pow_eq_monomial] using G.extend hd (s*c/Q) (c/Q^2)

namespace Octic

def seed_core_germ (t : ℝ) (tp : 0<t) : CoreGerm (E t+oddPart t) (t^2) where
  evenPart := C (9/16:ℝ)*X^2-C (3/4:ℝ)*X^3+C (9/32:ℝ)*X^4+
    C (t^2)*(X+C (76/17:ℝ)*X^2-C (220/51:ℝ)*X^3)+
    C (t^3*(60166953/4624))*(C (1/4:ℝ)*X^2-C (1/6:ℝ)*X^3)
  oddFactor := C (5*t^2)+C ((-23/2)*t^2+g*t^3)*X^2+C ((13/2)*t^2-(65/49)*g*t^3)*X^4
  axis := by simp
  slope := by simp [derivative_mul,derivative_pow]
  cubic := by simp; positivity
  sides := by rintro _ (rfl|rfl) r _ <;> simp [E,oddPart,B,H] <;> ring

private theorem physical_inputs {η : ℝ} {U : SeedShoulder 1} {M : SeedShoulder (-1)} (B : BalancedSeed η U M) :
    let P := E (√η)+oddPart (√η)
    P.eval 0=0 ∧ P.derivative.eval 0=0 ∧ P.natDegree=8 ∧ 0<P.leadingCoeff ∧
    (∀ x : ℝ, x≠0 → 0<P.eval x) ∧ Nonempty (CoreGerm P η) := by
  intro P
  obtain ⟨ed,ec,cd,_⟩ := B.degrees
  have low : (oddPart (√η)).natDegree<(E (√η)).natDegree := by omega
  have degree : P.natDegree=8 := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
  obtain ⟨z,d,_⟩ := side_germ 1 (√η)
  simp only [sideProfile,map_one,one_mul] at z d
  have positive : ∀ x : ℝ, x≠0 → 0<P.eval x := by
    intro x xn
    rcases lt_or_gt_of_ne xn with neg|pos
    · have h := B.positive (-1) (.inr rfl) (-x) (neg_pos.mpr neg)
      obtain ⟨even,odd⟩ := B.parity x
      simpa [sideProfile,even,odd,P] using h
    · simpa [sideProfile,P] using B.positive 1 (.inl rfl) x pos
  refine ⟨z,d,degree,?_,positive,?_⟩
  · rw [show P.leadingCoeff=(E (√η)).leadingCoeff from leadingCoeff_add_of_degree_lt' (degree_lt_degree low),
      leadingCoeff,ed,ec]; norm_num
  · have witness := seed_core_germ (√η) (Real.sqrt_pos.mpr B.parameter)
    rw [Real.sq_sqrt B.parameter.le] at witness
    exact ⟨witness⟩

theorem octic_matched_reference :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ Y>0, ∀ᶠ L : ℝ in atTop, ∃! a,
      a∈Ioo (-1:ℝ) 0 ∧ displacement (quadraticCore (E (√η)+oddPart (√η)) η L a) (verticalScale η L*Y)=0 := by
  obtain ⟨U,M,good⟩ := balanced_octic_seed
  filter_upwards [good] with η B Y yp
  obtain ⟨z,d,deg,top,pos,⟨G⟩⟩ := physical_inputs B
  exact core_matched_reference G B.parameter yp z d (by omega) (deg ▸ by decide +kernel) top pos

/-- The small-height and reference signs already give one actual physical
bracket of exact degree eight, prior to any cross-fold estimates. -/
theorem octic_physical_bracket :
    ∃ P : ℝ[X], P.eval 0=0 ∧ P.natDegree=8 ∧ Nonempty (Windows P 1) := by
  obtain ⟨U,M,good⟩ := balanced_octic_seed
  obtain ⟨η,B⟩ := good.exists
  let Q := E (√η)+oddPart (√η)
  obtain ⟨z,d,deg,top,pos,⟨G⟩⟩ := physical_inputs B
  change Q.eval 0=0 at z
  change Q.derivative.eval 0=0 at d
  change Q.natDegree=8 at deg
  have enough : 2<Q.natDegree := by omega
  have even : Even Q.natDegree := deg ▸ by decide +kernel
  obtain ⟨L,faces,lp⟩ := ((core_reference_faces G B.parameter (Y:=1) zero_lt_one z d enough even top pos).and
    (eventually_gt_atTop (0:ℝ))).exists
  let h := verticalScale η L
  let base := rescaled Q L h
  have hp : 0<h := div_pos (sq_pos_of_pos lp) B.parameter
  have zero : base.eval 0=0 := by simp [base,z]
  have ref : displacement (tilt base 0) h<0 := by simpa only [quadraticCore,Q,h,base,mul_one] using faces.2
  have flies (a : ℝ) (rot : a∈Icc (-1:ℝ) 0) (y : ℝ) (yp : 0<y) : Bilateral (tilt base a) y :=
    core_bilateral z d enough even top B.parameter lp rot yp
  have der := tilt_displacement_deriv_neg (a:=0) zero (flies 0 (by norm_num) h hp)
  have cont := (differentiableAt_of_deriv_ne_zero der.ne).continuousAt
  obtain ⟨a,atRef,inside,lt⟩ := (((cont.eventually_lt continuousAt_const ref).filter_mono (nhdsWithin_le_nhds (s:=Iio 0))).and
    (((eventually_gt_nhds (by norm_num : (-1:ℝ)<0)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have rot : a∈Ioo (-1:ℝ) 0 := ⟨inside,lt⟩
  have tiny := core_small_displacement (P:=Q) z d (η:=η) (L:=L) rot
  obtain ⟨x,sg,below,xp⟩ := (tiny.and (((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  let P := tilt base a
  refine ⟨P,by simpa [P] using zero,(core_degree B.parameter lp a (by omega : 1<Q.natDegree)).trans deg,⟨?_⟩⟩
  exact ⟨fun _ => x,fun _ => h,fun _ => below.le,fun i j lt => by omega,
    fun _ y hy => flies a (Ioo_subset_Icc_self rot) y ((show 0<x from xp).trans_le hy.1),
    fun _ => mul_neg_of_pos_of_neg sg.2 atRef⟩

end Octic

/-- Existing genuine brackets persist under an arbitrarily small new
leading monomial, then one linear tilt regularizes them in exact degree n. -/
theorem Windows.openCycles_of_degree_le {P : ℝ[X]} {k n : ℕ} (W : Windows P k) (zero : P.eval 0=0)
    (hn : 2≤n) (degree : P.natDegree≤n) : OpenCycles n k := by
  rcases degree.eq_or_lt with eq|gt
  · apply W.openCycles zero hn eq
    rw [← eq,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    rintro rfl
    simp at eq; omega
  let F := fun a : ℝ => P+C a*X^n
  have near := W.persist_family zero F 0 (by simp [F]) (affine_field_smooth P (X^n) 1)
  obtain ⟨a,⟨V,_,_⟩,ap⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin).exists
  have an := (show 0<a from ap).ne'
  have nz := coeff_eq_zero_of_natDegree_lt gt
  have top : (F a).coeff n≠0 := by simpa [F,nz,coeff_X_pow] using an
  have exactD : (F a).natDegree=n := (natDegree_add_eq_right_of_natDegree_lt
    (show P.natDegree<(C a*X^n).natDegree by rwa [natDegree_C_mul_X_pow _ _ an])).trans (natDegree_C_mul_X_pow n a an)
  exact V.openCycles (by simp [F,zero,zero_pow (by omega : n≠0)]) hn exactD top

theorem one_cycle_from_octic {n : ℕ} (hn : 8≤n) : OpenCycles n 1 := by
  obtain ⟨P,z,deg,⟨W⟩⟩ := Octic.octic_physical_bracket
  exact W.openCycles_of_degree_le z (by omega) (by omega)

end ClassicalLienard

