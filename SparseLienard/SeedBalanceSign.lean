module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedBalance

public section

/-! The sign of the balanced low coefficient for a seed with a positive
subleading odd monomial. Reflection identifies the two ordinary limits
of the even reference using its entire incoming graph. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter
open scoped Topology

theorem ordinaryGap_even {P : ℝ[X]} {ε c d K : ℝ} (divisible : X^2∣P) (he : 0<ε)
    (cp : 0<c) (dp : 2<d) (even : ∀ x, P.eval (-x)=P.eval x) (tail : ∀ x≥K, c*x^d≤P.eval x) :
    ordinaryGap P ε=0 := by
  have pr : ∀ x≥K, c*x^d≤P.eval (1*x) := by simpa
  have pl : ∀ x≥K, c*x^d≤P.eval ((-1)*x) := by simpa [even]
  let G := polynomialIncomingFamily divisible he (by norm_num : (1:ℝ)*1=1) cp dp pr
  let L : IncomingFamily (fun x => P.eval ((-1)*x)) ε := ⟨G.curve,fun v => by simpa only [neg_one_mul,even,one_mul] using G.solves v⟩
  exact sub_eq_zero.mpr (tendsto_nhds_unique (G.intercept_atTop divisible he (by norm_num) cp dp pr)
    (L.intercept_atTop divisible he (by norm_num) cp dp pl))

/-- For the actual seed with positive coefficients on its lowest even
and subleading odd powers, the unique low odd balance is negative. -/
theorem trinomial_balance_negative {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {a b ε : ℝ} (ap : 0<a) (bp : 0<b) (he : 0<ε) :
    balanceCoefficient (C a*X^(2*m)+C b*X^(2*m-1)) ε m<0 := by
  let d := 2*m
  let E : ℝ[X] := C a*X^d
  let Q := E+C b*X^(d-1)
  have dp : 2<(d:ℝ) := by exact_mod_cast (show 2<d by dsimp [d]; omega)
  have sm : (m:ℝ)<d := by exact_mod_cast (show m<d by dsimp [d]; omega)
  have sp : ((d-1:ℕ):ℝ)<d := by exact_mod_cast (show d-1<d by dsimp [d]; omega)
  have ev : ∀ x, E.eval (-x)=E.eval x := by
    intro x; simp [E,d,Even.neg_pow (even_two_mul m)]
  have de : X^2∣E := dvd_mul_of_dvd_right (pow_dvd_pow X (by dsimp [d]; omega)) _
  have tail (x : ℝ) (_ : 1≤x) : a*x^(d:ℝ)≤E.eval x := by simp [E]
  have zero := ordinaryGap_even de he ap dp ev tail
  have evenGap := odd_ordinary_gap_continuous_strictMono (m := d-1) de he ap dp
    (by dsimp [d]; omega) sp (show Odd (d-1) from ⟨m-1,by dsimp [d]; omega⟩) tail (by simpa only [ev] using tail)
  have positive : 0<ordinaryGap Q ε := by
    have gt := evenGap.2 bp
    simpa only [ordinaryGap,Q,map_zero,zero_mul,add_zero,show ordinaryLimit E ε 1-ordinaryLimit E ε (-1)=0 from zero] using gt
  obtain ⟨R,right⟩ := power_tail_add_monomial (P := E) (K := 1) (m := d-1) (by norm_num : (1:ℝ)*1=1) ap sp (by simpa only [one_mul] using tail) |b|
  obtain ⟨L,left⟩ := power_tail_add_monomial (P := E) (K := 1) (m := d-1) (by norm_num : (-1:ℝ)*(-1)=1) ap sp (by simpa only [neg_one_mul,ev] using tail) |b|
  have root := unique_ordinary_balance (add_monomial_double_zero de (by dsimp [d]; omega : 2≤d-1) b)
    he (half_pos ap) dp hm sm odd (K := max R L)
    (fun x hx => by simpa only [one_mul] using right x ((le_max_left ..).trans hx) b le_rfl)
    (fun x hx => by simpa only [neg_one_mul] using left x ((le_max_right ..).trans hx) b le_rfl)
  apply root.2.1.lt_iff_lt.mp
  change ordinaryGap (Q+C (balanceCoefficient Q ε m)*X^m) ε<ordinaryGap (Q+C 0*X^m) ε
  rw [show ordinaryGap (Q+C (balanceCoefficient Q ε m)*X^m) ε=0 from root.2.2.1,map_zero,zero_mul,add_zero]
  exact positive

/-- When the prepared field has the manuscript's two positive lowest
coefficients, its exact balance belongs to a compact negative interval. -/
theorem prepared_balance_negative_interval {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m) (oddM : Odd m)
    (el : ∀ i∈E.support, 2*m ≤ i) (ql : ∀ i∈Q.support, 2*m-1 ≤ i) (ec : 0<E.coeff (2*m))
    (qc : 0<Q.coeff (2*m-1)) (ep : ∀ x>0, 0<E.eval x) (dq : Q.natDegree<E.natDegree)
    (even : ∀ x, E.eval (-x)=E.eval x) (odd : ∀ x, Q.eval (-x)= -Q.eval x) {b : ℝ} (bp : 0<b) :
    ∃ l u : ℝ, l<u ∧ u<0 ∧ ∀ᶠ A in atTop, preparedBalance E Q m A b∈Set.Ioo l u := by
  obtain ⟨_,lim,_⟩ := prepared_balance_limit hm oddM el ql ec ep dq even odd b
  let r := balanceCoefficient (C (E.coeff (2*m))*X^(2*m)+C (b*Q.coeff (2*m-1))*X^(2*m-1)) 1 m
  have neg : r<0 := trinomial_balance_negative hm oddM ec (mul_pos bp qc) zero_lt_one
  exact ⟨r-1,r/2,by linarith,by linarith,(lim.eventually_const_lt (show r-1<r by linarith)).and
    (lim.eventually_lt_const (show r<r/2 by linarith))⟩

end SparseLienard
