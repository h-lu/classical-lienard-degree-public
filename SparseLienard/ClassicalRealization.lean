module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Coefficients
public import SparseLienard.ClassicalDivergence

@[expose] public section

/-! Physical-coordinate expansion of a sparse open family of hyperbolic
limit cycles. The multiplier is the exponential of the divergence integral. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target

def ClassicalHyperbolicOrbit (P : ℝ[X]) (O : Set Plane) : Prop :=
  (∃ V : Set Plane, IsOpen V ∧ O⊆V ∧ ∀ O', PeriodicOrbit (field P 1) O' → O'⊆V → O'=O) ∧
  ∃ (γ : ℝ → Plane) (T : ℝ), 0<T ∧ Function.Periodic γ T ∧
    (∀ t, HasDerivAt γ ![γ t 1-P.eval (γ t 0),-(γ t 0)] t) ∧ (∃ s t, γ s≠γ t) ∧
    range γ=O ∧ Real.exp (∫ t in (0:ℝ)..T, -P.derivative.eval (γ t 0))≠1

theorem classical_hyperbolic_orbit {P : ℝ[X]} {O : Set Plane} (cycle : HyperbolicLimitCycle (field P 1) O) :
    ClassicalHyperbolicOrbit P O := by
  obtain ⟨isol,γ,T,sol,image,nonzero⟩ := cycle
  refine ⟨isol,γ,T,sol.1,sol.2.1,?_,sol.2.2.2,image,fun eq => nonzero (by
    simpa only [divergence_field] using Real.exp_injective (eq.trans Real.exp_zero.symm))⟩
  intro t
  have coords : fieldValue (field P 1) (γ t)=![γ t 1-P.eval (γ t 0),-(γ t 0)] := by
    funext i; fin_cases i <;> simp
  exact coords ▸ sol.2.2.1 t

theorem openRealization.classical_family {S : Finset ℕ} {n : ℕ} (family : openRealization S n) :
    ∃ U : Set (S → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive S c
      P.support=S ∧ (∀ i, c i≠0) ∧
      ∃ O : Fin n → Set Plane, Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  obtain ⟨U,op,inh,all⟩ := family
  refine ⟨U,op,inh,fun c inside => ?_⟩
  obtain ⟨sp,O,inj,cycle⟩ := all c inside
  refine ⟨sp,?_,O,inj,fun i => classical_hyperbolic_orbit (cycle i)⟩
  intro i
  have nz := mem_support_iff.mp (show i.val∈(primitive S c).support by rw [sp]; exact i.property)
  simpa only [coeff_primitive,dite_eq_left i.property] using nz

end SparseLienard

