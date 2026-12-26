module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MultiValleyActions
public import SparseLienard.PreparedActionTransfer
public import SparseLienard.PreparedBalance
public import SparseLienard.AlternatingCycles

@[expose] public section

/-! A common preparation and exact balance for a finite list of signed
positive tests. No choice of the seed coefficient is made per test. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology

structure PreparationProfile (E Q : ℝ[X]) (m : ℕ) : Prop where
  seed_min : 2 ≤ m
  seed_odd : Odd m
  even_low : ∀ i∈E.support, 2*m ≤ i
  odd_low : ∀ i∈Q.support, 2*m-1 ≤ i
  coefficient : 0<E.coeff (2*m)
  positive : ∀ x>0, 0<E.eval x
  degree : Q.natDegree<E.natDegree
  leading : 0<E.leadingCoeff
  even_eval : ∀ x, E.eval (-x)=E.eval x
  odd_eval : ∀ x, Q.eval (-x)= -Q.eval x

theorem PreparationProfile.double_zero {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m) :
    X^2∣E ∧ X^2∣Q := by
  have hm := P.seed_min
  exact ⟨(pow_dvd_pow X (by omega : 2 ≤ 2*m)).trans (dvd_X_pow_of_support_lower P.even_low),
    (pow_dvd_pow X (by omega : 2 ≤ 2*m-1)).trans (dvd_X_pow_of_support_lower P.odd_low)⟩

theorem PreparationProfile.axis_data {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m) :
    E.eval 0=0 ∧ E.derivative.eval 0=0 ∧ Q.eval 0=0 :=
  ⟨((double_zero_iff _).mp P.double_zero.1).1,((double_zero_iff _).mp P.double_zero.1).2,
   ((double_zero_iff _).mp P.double_zero.2).1⟩

/-- Both signs at a single height refer to the two ordinary lower hits
and the two physical inward trajectories from the same terminal height. -/
def SignedPositiveHits (P : ℝ[X]) (h so si : ℝ) : Prop :=
  ∃ op om ip im : ℝ, Nonempty (HalfFlight (field P 1) 1 h op) ∧
    Nonempty (HalfFlight (field P 1) (-1) h om) ∧ PhysicalIncomingMark P 1 h ip ∧
    PhysicalIncomingMark P (-1) h im ∧ 0<so*(om-op) ∧ 0<si*(ip-im)

theorem PositiveActionTest.prepared_hits {E Q g : ℝ[X]} {m : ℕ} {h vo vi so si b B : ℝ}
    (test : PositiveActionTest E Q g h vo vi) (P : PreparationProfile E Q m)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (hp : 0<h) (os : 0<so*vo) (isg : 0<si*vi)
    (bp : 0<b) (bn : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam| ≤ B →
      let F := preparedPolynomial E Q m T b lam
      ordinaryLimit F 1 1=ordinaryLimit F 1 (-1) → SignedPositiveHits F (T^(2*m)*h) so si := by
  have hm := P.seed_min
  have deg := le_natDegree_of_ne_zero P.coefficient.ne'
  have ed := (pow_dvd_pow X (by omega : 2 ≤ 2*m)).trans (dvd_X_pow_of_support_lower P.even_low)
  have qd := (pow_dvd_pow X (by omega : 2 ≤ 2*m-1)).trans (dvd_X_pow_of_support_lower P.odd_low)
  have o := physical_ordinary_sign_of_variation (minCut := test.window.right) test.window gd hm P.seed_odd
    P.leading (by omega) P.degree (by omega) ed qd P.even_eval P.odd_eval hp os bp bn
    (fun k w A cut _ dA => test.ordinary _ k w A cut dA)
  have i := physical_incoming_sign_of_variation gd hm P.seed_odd P.leading (by omega) P.degree (by omega)
    ed qd P.even_eval P.odd_eval hp isg bp bn (fun k w A cut => test.incoming _ k w A cut)
  filter_upwards [o,i] with T ord inc
  intro lam hl
  dsimp only
  intro bal
  obtain ⟨op,om,OP,OM,os⟩ := ord lam hl
  obtain ⟨ip,im,IP,IM,ins⟩ := inc lam hl
  rw [bal] at os ins
  exact ⟨op,om,ip,im,OP,OM,IP,IM,by simpa using os,by simpa using ins⟩

/-- All signed derivatives in a finite family are realized at the unique
balance of one preparation. The heights need no common order or orientation. -/
theorem PreparationProfile.balanced_hits {ι : Type*} [Finite ι] {E Q g : ℝ[X]} {m : ℕ}
    (P : PreparationProfile E Q m) (gd : ∀ x, E.derivative.eval x=x*g.eval x)
    (h so si : ι → ℝ) (pos : ∀ i, 0<h i)
    (tests : ∀ i, ∃ vo vi : ℝ, Nonempty (PositiveActionTest E Q g (h i) vo vi) ∧
      0<so i*vo ∧ 0<si i*vi) {b : ℝ} (bp : 0<b) :
    ∀ᶠ T : ℝ in atTop, let lam := preparedBalance E Q m T b
      let F := preparedPolynomial E Q m T b
      (∀ a, ordinaryLimit (F a) 1 1=ordinaryLimit (F a) 1 (-1) ↔ a=lam) ∧
      ∀ i, SignedPositiveHits (F lam) (T^(2*m)*h i) (so i) (si i) := by
  obtain ⟨_,_,B,Bp,balanced⟩ := prepared_balance_limit P.seed_min P.seed_odd P.even_low P.odd_low P.coefficient
    P.positive P.degree P.even_eval P.odd_eval b
  choose vo vi actions signs using tests
  have each i := (actions i).some.prepared_hits P gd (pos i) (signs i).1 (signs i).2 bp Bp.le
  filter_upwards [balanced,eventually_all.mpr each] with T bal all
  exact ⟨bal.2,fun i => all i _ bal.1 ((bal.2 _).mpr rfl)⟩

/-- Arbitrarily many signed ordinary brackets, all on the same exactly
balanced classical field. Incoming signs are recorded separately. -/
theorem PreparationProfile.balanced_positive_list {E Q g : ℝ[X]} {m n : ℕ} (P : PreparationProfile E Q m)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (h vo vi si : Fin (n+1) → ℝ) (orientation : ℝ)
    (ord : StrictMono h) (pos : ∀ i, 0<h i) (tests : ∀ i, Nonempty (PositiveActionTest E Q g (h i) (vo i) (vi i)))
    (signed : ∀ i, 0<((-1:ℝ)^i.val*orientation)*vo i ∧ 0<si i*vi i) {b : ℝ} (bp : 0<b) :
    ∀ᶠ T : ℝ in atTop,
      let lam := preparedBalance E Q m T b
      let F := preparedPolynomial E Q m T b lam
      let y := fun i => T^(2*m)*h i
      ordinaryLimit F 1 1=ordinaryLimit F 1 (-1) ∧
      (∀ i, SignedPositiveHits F (y i) ((-1:ℝ)^i.val*orientation) (si i)) ∧
      ∃ O : Fin n → Set Plane, Function.Injective O ∧ ∀ i, PeriodicOrbit (field F 1) (O i) ∧
        IsolatedOrbit (field F 1) (O i) ∧ ∃ v∈Ioo (y i.castSucc) (y i.succ), O i∩upperAxis={axis v} := by
  have all := P.balanced_hits gd h (fun i => (-1:ℝ)^i.val*orientation) si pos
    (fun i => ⟨vo i,vi i,tests i,signed i⟩) bp
  filter_upwards [all,eventually_gt_atTop (0:ℝ)] with T bal tp
  let lam := preparedBalance E Q m T b
  let F := preparedPolynomial E Q m T b lam
  let y := fun i => T^(2*m)*h i
  have equal : ordinaryLimit F 1 1=ordinaryLimit F 1 (-1) := (bal.1 lam).mpr rfl
  have hits i : SignedPositiveHits F (y i) ((-1:ℝ)^i.val*orientation) (si i) := bal.2 i
  obtain ⟨dvd,flights⟩ := prepared_all_flights P.seed_min P.even_low P.odd_low P.coefficient P.positive P.degree
    P.even_eval P.odd_eval tp b lam
  refine ⟨equal,hits,isolated_cycles_of_signed_alternation (orientation := orientation) dvd zero_lt_one y
    (fun i j ij => mul_lt_mul_of_pos_left (ord ij) (pow_pos tp _)) (fun i => mul_pos (pow_pos tp _) (pos i)) flights ?_⟩
  intro i
  obtain ⟨op,om,_,_,OP,OM,_,_,sig,_⟩ := hits i
  rw [lowerHit_eq OM.some,lowerHit_eq OP.some,← mul_assoc]
  exact sig

end SparseLienard
