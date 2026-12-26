module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedVariation

public section

/-! The full Stieltjes first variation, including the moving radial weight. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem radial_weight_unique {g k : ℝ[X]} (eq : ∀ x, x*g.eval x=x*k.eval x) : g=k := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  exact Polynomial.funext (fun x => by simpa using eq x)

theorem inwardWeightedAction_perturbed (g k w : ℝ[X]) (z : ℝ × ℝ) {A : ℝ} (ap : 0 ≤ A)
    {m : ℝ → ℝ} (mc : ContinuousOn m (Icc 0 A)) :
    inwardWeightedAction m (perturbedPolynomial g k w z) A =
      inwardWeightedAction m g A+z.1*inwardWeightedAction m k A+z.2*inwardWeightedAction m w A := by
  have it (p : ℝ[X]) : IntervalIntegrable (fun x => m x*p.derivative.eval x) volume 0 A := (mc.mul p.derivative.continuous.continuousOn).intervalIntegrable_of_Icc (μ := volume) ap
  have ii (x : ℝ) : m x*(perturbedPolynomial g k w z).derivative.eval x =
      m x*g.derivative.eval x+z.1*(m x*k.derivative.eval x)+z.2*(m x*w.derivative.eval x) := by
    simp only [perturbedPolynomial_derivative,perturbedPolynomial_eval,perturbedProfile]; ring
  simp only [inwardWeightedAction,ii,perturbedPolynomial_eval,perturbedProfile]
  rw [intervalIntegral.integral_add ((it g).add ((it k).const_mul z.1)) ((it w).const_mul z.2),
    intervalIntegral.integral_add (it g) ((it k).const_mul z.1),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

/-- First variation integrated to an interior radius of the common cutoff. -/
theorem profileCap_prefix_variation {E Q R : ℝ[X]} (g k w : ℝ[X]) {h A : ℝ} (ap : 0 ≤ A) {cut : ℝ} (inside : A ≤ cut)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) {χ : ℝ → ℝ}
    (atA : HasDerivAt (fun t => profileCap E Q R (t,s t) h cut A) (χ A) 0)
    (atZ : HasDerivAt (fun t => profileCap E Q R (t,s t) h cut 0) (χ 0) 0)
    (der : ∀ᵐ x ∂volume.restrict (Ioc 0 A), HasDerivAt (fun t => profileCap E Q R (t,s t) h cut x) (χ x) 0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h cut)
      (perturbedPolynomial g k w (t,s t)) A)
      (inwardWeightedAction χ g A+inwardWeightedAction (profileCap E Q R 0 h cut) k A) 0 := by
  let W := fun (p : ℝ[X]) (t : ℝ) => inwardWeightedAction (profileCap E Q R (t,s t) h cut) p A
  have weight (p : ℝ[X]) : HasDerivAt (W p) (inwardWeightedAction χ p A) 0 :=
    profileCap_weight_variation_to p ap inside sd sz atA atZ der
  have total := ((weight g).add ((hasDerivAt_id (0:ℝ)).mul (weight k))).add (sd.mul (weight w))
  have moved (t : ℝ) : W g t+t*W k t+s t*W w t =
      inwardWeightedAction (profileCap E Q R (t,s t) h cut) (perturbedPolynomial g k w (t,s t)) A :=
    (inwardWeightedAction_perturbed g k w (t,s t) ap ((profileCap_continuous E Q R (t,s t) h cut).mono (Icc_subset_Icc_right inside))).symm
  have eq : (fun t => W g t+t*W k t+s t*W w t) = _ := funext moved
  rw [← eq]
  change HasDerivAt (fun t => W g t+t*W k t+s t*W w t) _ 0 at total
  simpa only [id_eq,zero_mul,add_zero,one_mul,zero_add,W,sz,
    show ((0:ℝ),(0:ℝ))=(0 : ℝ × ℝ) from rfl] using total

theorem cappedInwardAction_variation {E Q R : ℝ[X]} (g k w : ℝ[X]) {h A : ℝ} (ap : 0 ≤ A)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) {χ : ℝ → ℝ}
    (atA : HasDerivAt (fun t => profileCap E Q R (t,s t) h A A) (χ A) 0)
    (atZ : HasDerivAt (fun t => profileCap E Q R (t,s t) h A 0) (χ 0) 0)
    (der : ∀ᵐ x ∂volume.restrict (Ioc 0 A), HasDerivAt (fun t => profileCap E Q R (t,s t) h A x) (χ x) 0) :
    HasDerivAt (fun t => cappedInwardAction (perturbedProfile E Q R (t,s t))
      (perturbedPolynomial g k w (t,s t)) h A)
      (inwardWeightedAction χ g A+inwardWeightedAction (profileCap E Q R 0 h A) k A) 0 :=
  profileCap_prefix_variation g k w ap le_rfl sd sz atA atZ der

end SparseLienard
