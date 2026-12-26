module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Returns

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory SignType
open scoped Topology

/-- All matched references acquire the same prescribed orientation under
one linear tilt. Old strict samples retain their signs and genuine flights. -/
theorem detune_references {P : ℝ[X]} (zero : P.eval 0=0) {r s : ℕ} (ref : Fin r → ℝ) (old : Fin s → ℝ)
    (rf : ∀ i, Bilateral P (ref i)) (rz : ∀ i, displacement P (ref i)=0)
    (ofl : ∀ i, Bilateral P (old i)) (oz : ∀ i, displacement P (old i) ≠ 0) :
    ∀ᶠ a in 𝓝 (0:ℝ),
      (∀ i, Bilateral (tilt P a) (ref i) ∧ sign (displacement (tilt P a) (ref i))=sign (-a)) ∧
      (∀ i, Bilateral (tilt P a) (old i) ∧ 0 < displacement P (old i)*displacement (tilt P a) (old i)) := by
  have flight {h : ℝ} (both : Bilateral P h) : ∀ᶠ a in 𝓝 (0:ℝ), Bilateral (tilt P a) h := by
    have side {σ : ℝ} (mem : σ ∈ ({(1:ℝ),-1} : Set ℝ)) (nz : σ ≠ 0) := compact_flight_neighborhood
      (tilt P) 1 (affine_field_smooth P X 1) 0 (by simpa using zero) (isCompact_singleton (x:=h)) nz
      (fun y hy => by simpa only [tilt_zero,mem_singleton_iff.mp hy] using both σ mem)
    filter_upwards [side (σ:=1) (by simp) one_ne_zero,side (σ:= -1) (by simp) (by norm_num)] with a right left σ mem
    rcases mem with e|e
    · exact e ▸ right h (mem_singleton h)
    · change σ= -1 at e; exact e ▸ left h (mem_singleton h)
  have refs (i : Fin r) : ∀ᶠ a in 𝓝 (0:ℝ), Bilateral (tilt P a) (ref i) ∧
      sign (displacement (tilt P a) (ref i))=sign (-a) := by
    have neg := tilt_displacement_deriv_neg (a:=0) zero (by simpa using rf i)
    have eq := eventually_nhdsWithin_sign_eq_of_deriv_neg neg (by simpa using rz i)
    simpa only [zero_sub] using (flight (rf i)).and eq
  have olds (i : Fin s) : ∀ᶠ a in 𝓝 (0:ℝ), Bilateral (tilt P a) (old i) ∧
      0 < displacement P (old i)*displacement (tilt P a) (old i) := by
    have neg := tilt_displacement_deriv_neg (a:=0) zero (by simpa using ofl i)
    have cont := (differentiableAt_of_deriv_ne_zero neg.ne).continuousAt
    have tested := continuousAt_const.eventually_lt (cont.const_mul (displacement P (old i)))
      (by simpa only [tilt_zero] using mul_self_pos.mpr (oz i))
    exact (flight (ofl i)).and tested
  exact (eventually_all.mpr refs).and (eventually_all.mpr olds)

end ClassicalLienard
