module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PeriodicSection
public import SparseLienard.AnalyticReturn
public import SparseLienard.OrdinaryLimit

public section

/-! Ordered signs of two actual half-returns give distinct isolated orbit images. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target

/-- A common orientation may have either sign. Reciprocal choices
of the displacement convention give opposite consecutive endpoints. -/
theorem opposite_of_signed_alternation {n : ℕ} (d : Fin (n+1) → ℝ) (ω : ℝ)
    (signed : ∀ i, 0<(-1:ℝ)^i.val*(ω*(-d i))) (i : Fin n) :
    (d i.castSucc<0 ∧ 0<d i.succ) ∨ (0<d i.castSucc ∧ d i.succ<0) := by
  let w := (-1:ℝ)^i.val*ω
  have prod := mul_pos (signed i.castSucc) (signed i.succ)
  simp only [Fin.val_castSucc,Fin.val_succ,pow_succ,mul_neg_one] at prod
  have forced : 0< -(w^2)*(d i.castSucc*d i.succ) := by
    convert prod using 1
    dsimp only [w]; ring
  have neg : d i.castSucc*d i.succ<0 := by
    by_contra! bad
    exact forced.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) bad)
  exact (mul_neg_iff.mp neg).symm

/-- Each adjacent pair of launches gives a physical isolated orbit. Its
unique upper-axis intersection distinguishes it from all the other orbits. -/
theorem isolated_cycles_of_signed_alternation {orientation : ℝ} {P : ℝ[X]} {ε : ℝ} {k : ℕ} (divisible : X^2∣P) (he : 0<ε)
    (h : Fin (k+1) → ℝ) (inc : StrictMono h) (pos : ∀ i, 0<h i)
    (flights : ∀ y>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field P ε) σ y (lowerHit (field P ε) σ y)))
    (signs : ∀ i, 0<(-1:ℝ)^i.val*(orientation*(lowerHit (field P ε) (-1) (h i)-lowerHit (field P ε) 1 (h i)))) :
    ∃ O : Fin k → Set Plane, Function.Injective O ∧ ∀ i,
      PeriodicOrbit (field P ε) (O i) ∧ IsolatedOrbit (field P ε) (O i) ∧
      ∃ y∈Ioo (h i.castSucc) (h i.succ), O i∩upperAxis={axis y} := by
  let X := field P ε
  let gap := fun y => lowerHit X 1 y-lowerHit X (-1) y
  have axisZero := ((double_zero_iff P).mp divisible).1
  have analytic : AnalyticOnNhd ℝ gap (Ioi 0) := by
    intro y yp
    exact (analytic_lowerHit axisZero one_ne_zero (flights y yp 1 (.inl rfl)).some).sub
      (analytic_lowerHit axisZero (neg_ne_zero.mpr one_ne_zero) (flights y yp (-1) (.inr rfl)).some)
  have someTest : ∃ y∈Ioi 0, lowerHit X 1 y ≠ lowerHit X (-1) y := by
    refine ⟨h 0,pos 0,fun eq => ?_⟩
    have s := signs 0
    dsimp only [X] at eq
    simp only [eq,sub_self,mul_zero] at s
    exact s.false
  have bracket (i : Fin k) : ∃ y∈Ioo (h i.castSucc) (h i.succ), ∃ O,
      PeriodicOrbit X O ∧ O∩upperAxis={axis y} := by
    apply orbit_in_bracket axisZero (inc Fin.castSucc_lt_succ).le
    · intro y hy σ side
      exact ⟨_,flights y ((pos _).trans_le hy.1) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side)⟩
    · exact opposite_of_signed_alternation (fun i => gap (h i)) orientation (by simpa only [gap,X,neg_sub] using signs) i
  choose y inside O orbit mark using bracket
  have order : StrictMono y := by
    intro i j lt
    have disjoint : i.succ≤j.castSucc := lt
    exact ((inside i).2.trans_le (inc.monotone disjoint)).trans (inside j).1
  refine ⟨O,fun i j eq => order.injective (axis_injective (singleton_injective
    ((mark i).symm.trans ((congrArg (·∩upperAxis) eq).trans (mark j))))),fun i => ?_⟩
  exact ⟨orbit i,isolated_orbit_of_analytic_gap divisible he (orbit i) (mark i)
    ((pos i.castSucc).trans (inside i).1 : y i∈Ioi 0) isPreconnected_Ioi analytic someTest,y i,inside i,mark i⟩

theorem isolated_cycles_of_alternating {P : ℝ[X]} {ε : ℝ} {k : ℕ} (divisible : X^2∣P) (he : 0<ε)
    (h : Fin (k+1) → ℝ) (inc : StrictMono h) (pos : ∀ i, 0<h i)
    (flights : ∀ y>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field P ε) σ y (lowerHit (field P ε) σ y)))
    (signs : ∀ i, 0<(-1:ℝ)^i.val*(lowerHit (field P ε) (-1) (h i)-lowerHit (field P ε) 1 (h i))) :
    ∃ O : Fin k → Set Plane, Function.Injective O ∧ ∀ i,
      PeriodicOrbit (field P ε) (O i) ∧ IsolatedOrbit (field P ε) (O i) ∧
      ∃ y∈Ioo (h i.castSucc) (h i.succ), O i∩upperAxis={axis y} := by
  apply isolated_cycles_of_signed_alternation (orientation := 1) divisible he h inc pos flights
  simpa only [one_mul] using signs

end SparseLienard
