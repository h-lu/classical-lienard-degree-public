module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.BalanceFamily
public import SparseLienard.PreparationFamily
public import SparseLienard.PositivePolynomialRatio

@[expose] public section

/-! Exact simultaneous tail balance for the growing-scale classical preparation.
The needed power bounds follow from positivity, support and degree. -/
noncomputable section
namespace SparseLienard
open Filter Polynomial
open scoped Topology

theorem prepared_common_power_tail {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    (el : ∀ i∈E.support, 2*m ≤ i) (ql : ∀ i∈Q.support, 2*m-1 ≤ i)
    (ec : 0<E.coeff (2*m)) (ep : ∀ x>0, 0<E.eval x) (dq : Q.natDegree<E.natDegree)
    (even : ∀ x, E.eval (-x)=E.eval x) (odd : ∀ x, Q.eval (-x)= -Q.eval x) (b : ℝ) :
    ∃ c>0, ∃ K≥(1:ℝ), ∀ A>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ x≥K,
      c*x^(2*m)≤(preparedPolynomial E Q m A b 0).eval (σ*x) := by
  let d := 2*m
  obtain ⟨c,cp,B,bp,control⟩ := preparation_profile_bounds (by omega : 0<2*m) el ql ec ep dq
  let K := max 1 (2*|b| *B)
  refine ⟨c/2,half_pos cp,K,le_max_left ..,?_⟩
  intro A ap σ side x kx
  let y := x/A
  have xp := zero_lt_one.trans_le ((le_max_left 1 _).trans kx)
  have yp : 0≤y := (div_pos xp ap).le
  let V := A^d*E.eval y
  let Z := b*A^(d-1)*Q.eval (σ*y)
  have even' : E.eval (σ*y)=E.eval y := by rcases side with rfl|rfl <;> simp [even]
  have odd' : |Q.eval (σ*y)|=|Q.eval y| := by rcases side with rfl|rfl <;> simp [odd]
  have leV : c*x^d≤V := by
    have val := mul_le_mul_of_nonneg_left (control y yp).1 (pow_pos ap d).le
    calc c*x^d=A^d*(c*y^d) := by dsimp [y]; rw [div_pow]; field_simp
         _ ≤ _ := val
  have nonneg : 0≤V := (mul_nonneg cp.le (pow_nonneg xp.le d)).trans leV
  have scale : A^(d-1)*A=A^d := by rw [← pow_succ,Nat.sub_add_cancel (by dsimp [d]; omega)]
  have ax : A*y=x := mul_div_cancel₀ _ ap.ne'
  have err : x*|Z| ≤ |b| *B*V := by
    have cmp := mul_le_mul_of_nonneg_left (control y yp).2 (mul_nonneg (abs_nonneg b) (pow_pos ap d).le)
    dsimp only [V,Z]
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos ap _),odd']
    calc
      _ = |b| *A^d*(y*|Q.eval y|) := by rw [← scale,← ax]; ring
      _ ≤ _ := cmp.trans_eq (by ring)
  have zz : |Z|≤V/2 := by
    apply le_of_mul_le_mul_left (a := x) _ xp
    linarith only [err,mul_le_mul_of_nonneg_right ((le_max_right 1 (2*|b| *B)).trans kx) nonneg]
  have eq : (preparedPolynomial E Q m A b 0).eval (σ*x)=V+Z := by
    simp only [preparedPolynomial,map_zero,zero_mul,add_zero,eval_add,eval_rescaled,mul_div_assoc,even',V,Z,y,d]
  rw [eq]
  linarith only [leV,neg_abs_le Z,zz]

/-- Power tail of each side of the literal prepared polynomial, including
an arbitrary coefficient on the low monomial. -/
theorem prepared_side_tails {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    (el : ∀ i∈E.support, 2*m ≤ i) (ql : ∀ i∈Q.support, 2*m-1 ≤ i)
    (ec : 0<E.coeff (2*m)) (ep : ∀ x>0, 0<E.eval x) (dq : Q.natDegree<E.natDegree)
    (even : ∀ x, E.eval (-x)=E.eval x) (odd : ∀ x, Q.eval (-x)= -Q.eval x)
    {A : ℝ} (ap : 0<A) (b a : ℝ) :
    let P := preparedPolynomial E Q m A b a
    X^2∣P ∧ ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ c>0, ∃ K : ℝ, ∀ x≥K, c*x^((2*m:ℕ):ℝ)≤P.eval (σ*x) := by
  obtain ⟨c,cp,K,_,tail⟩ := prepared_common_power_tail hm el ql ec ep dq even odd b
  have ed : X^2∣E := (pow_dvd_pow X (by omega : 2≤2*m)).trans (dvd_X_pow_of_support_lower el)
  have qd : X^2∣Q := (pow_dvd_pow X (by omega : 2≤2*m-1)).trans (dvd_X_pow_of_support_lower ql)
  have dvd : X^2∣preparedPolynomial E Q m A b a :=
    add_monomial_double_zero (dvd_add (rescaled_double_zero ed ..) (rescaled_double_zero qd ..)) hm a
  refine ⟨dvd,fun σ side => ?_⟩
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨M,uniform⟩ := power_tail_add_monomial (d := ((2*m:ℕ):ℝ)) unit cp (by exact_mod_cast (show m<2*m by omega))
    (P := preparedPolynomial E Q m A b 0) (K := K) (by simpa only [Real.rpow_natCast] using tail A ap σ side) |a|
  exact ⟨c/2,half_pos cp,M,fun x hx => by
    simpa only [preparedPolynomial,map_zero,zero_mul,add_zero] using uniform x hx a le_rfl⟩

/-- Both actual first half-flights exist for all positive launch heights
and every value of the low-order coefficient. -/
theorem prepared_all_flights {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    (el : ∀ i∈E.support, 2*m ≤ i) (ql : ∀ i∈Q.support, 2*m-1 ≤ i)
    (ec : 0<E.coeff (2*m)) (ep : ∀ x>0, 0<E.eval x) (dq : Q.natDegree<E.natDegree)
    (even : ∀ x, E.eval (-x)=E.eval x) (odd : ∀ x, Q.eval (-x)= -Q.eval x)
    {A : ℝ} (ap : 0<A) (b a : ℝ) :
    let P := preparedPolynomial E Q m A b a
    X^2∣P ∧ ∀ y>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field P 1) σ y (lowerHit (field P 1) σ y)) := by
  obtain ⟨dvd,tail⟩ := prepared_side_tails hm el ql ec ep dq even odd ap b a
  refine ⟨dvd,fun y yp σ side => ?_⟩
  obtain ⟨c,cp,K,bound⟩ := tail σ side
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  exact (ordinary_return_limit dvd zero_lt_one unit cp (by exact_mod_cast (show 2≤2*m by omega)) bound).1 y yp

def preparedBalance (E Q : ℝ[X]) (m : ℕ) (A b : ℝ) :=
  balanceCoefficient (preparedPolynomial E Q m A b 0) 1 m

/-- Every sufficiently large preparation has one real coefficient making
the two actual ordinary limits equal. It converges to the unique balance
of the literal seed and stays in a common bounded coefficient interval. -/
theorem prepared_balance_limit {E Q : ℝ[X]} {m : ℕ} (hm : 2 ≤ m) (oddM : Odd m)
    (el : ∀ i∈E.support, 2*m ≤ i) (ql : ∀ i∈Q.support, 2*m-1 ≤ i) (ec : 0<E.coeff (2*m))
    (ep : ∀ x>0, 0<E.eval x) (dq : Q.natDegree<E.natDegree)
    (even : ∀ x, E.eval (-x)=E.eval x) (odd : ∀ x, Q.eval (-x)= -Q.eval x) (b : ℝ) :
    let seed := C (E.coeff (2*m))*X^(2*m)+C (b*Q.coeff (2*m-1))*X^(2*m-1)
    (∀ a, ordinaryGap (seed+C a*X^m) 1=0 ↔ a=balanceCoefficient seed 1 m) ∧
    Tendsto (fun A => preparedBalance E Q m A b) atTop (𝓝 (balanceCoefficient seed 1 m)) ∧
    ∃ B>0, ∀ᶠ A in atTop, |preparedBalance E Q m A b|≤B ∧
      ∀ a, ordinaryLimit (preparedPolynomial E Q m A b a) 1 1=ordinaryLimit (preparedPolynomial E Q m A b a) 1 (-1) ↔
        a=preparedBalance E Q m A b := by
  let F := preparedFieldFamily E Q m b
  let s := fun A : ℝ => max 1 A
  have sp (A : ℝ) : 0<s A := zero_lt_one.trans_le (le_max_left ..)
  have same : ∀ᶠ A in atTop, s A=A := (eventually_ge_atTop (1:ℝ)).mono fun _ le => max_eq_right le
  have ul : Tendsto (fun A => (s A)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.congr' (same.mono fun _ eq => congrArg Inv.inv eq.symm)
  have atA (A : ℝ) : specialize F (s A)⁻¹=preparedPolynomial E Q m (s A) b 0 := by
    simpa only [map_zero,zero_mul,add_zero] using preparedFieldFamily_at el ql (sp A) b 0
  have base := preparedFieldFamily_zero el ql b
  have ed : X^2∣E := (pow_dvd_pow X (by omega : 2≤2*m)).trans (dvd_X_pow_of_support_lower el)
  have qd : X^2∣Q := (pow_dvd_pow X (by omega : 2≤2*m-1)).trans (dvd_X_pow_of_support_lower ql)
  have dbl (A : ℝ) : X^2∣specialize F (s A)⁻¹ := by
    rw [atA,preparedPolynomial,map_zero,zero_mul,add_zero]
    exact dvd_add (rescaled_double_zero ed ..) (rescaled_double_zero qd ..)
  have axis : X^2∣specialize F 0 := by
    rw [show specialize F 0=_ from base]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
  obtain ⟨c,cp,K,_,tail⟩ := prepared_common_power_tail hm el ql ec ep dq even odd b
  obtain ⟨roots,root,lim,B,bp,bounded⟩ := family_balance F ul zero_lt_one cp (by omega : 2<2*m)
    hm (by omega) oddM axis dbl (fun σ side i x kx => by rw [atA]; exact tail (s i) (sp i) σ side x kx)
  simp only [atA] at roots lim bounded
  dsimp only
  rw [← base]
  refine ⟨root,lim.congr' (same.mono fun A eq => congrArg (fun z => preparedBalance E Q m z b) eq),B,bp,?_⟩
  filter_upwards [same,bounded] with A eq bound
  have rr := roots A
  rw [eq] at rr bound
  refine ⟨bound,fun a => ?_⟩
  simpa only [ordinaryGap,preparedBalance,preparedPolynomial,map_zero,zero_mul,add_zero,sub_eq_zero] using rr a

end SparseLienard
