module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialVariation

@[expose] public section

/-! Differentiate the literal slow-divergence integral of a polynomial
profile along moving endpoints. The second perturbation may be any
function with value and first derivative zero at the base parameter. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter Set MeasureTheory
open scoped Topology

def perturbedProfile (E Q R : ℝ[X]) (z : ℝ × ℝ) (x : ℝ) :=
  E.eval x+z.1*Q.eval x+z.2*R.eval x

def radialArc (E Q R : ℝ[X]) (z : ℝ × ℝ) (lo hi : ℝ) :=
  ∫ x in lo..hi, (perturbedProfile E.derivative Q.derivative R.derivative z x)^2/x

private def moment (g k : ℝ[X]) (a : ℝ) := ∫ x in (0:ℝ)..a, x*g.eval x*k.eval x

private theorem moment_hasDerivAt (g k : ℝ[X]) (a : ℝ) :
    HasDerivAt (moment g k) (a*g.eval a*k.eval a) a := by
  have cont := (continuous_id.mul g.continuous).mul k.continuous
  exact intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
    cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt

private def primitiveArc (g k v : ℝ[X]) (z : ℝ × ℝ) (a : ℝ) :=
  moment g g a+2*z.1*moment g k a+2*z.2*moment g v a+
    z.1^2*moment k k a+(2*z.1*z.2)*moment k v a+z.2^2*moment v v a

private theorem primitiveArc_eq (g k v : ℝ[X]) (z : ℝ × ℝ) (a : ℝ) :
    primitiveArc g k v z a=∫ x in (0:ℝ)..a, x*(perturbedProfile g k v z x)^2 := by
  let f := fun x : ℝ => x*(perturbedProfile g k v z x)^2
  have fc : Continuous f := by unfold f perturbedProfile; fun_prop
  have der (x : ℝ) : HasDerivAt (primitiveArc g k v z) (f x) x := by
    have d := (((((moment_hasDerivAt g g x).add ((moment_hasDerivAt g k x).const_mul (2*z.1))).add
      ((moment_hasDerivAt g v x).const_mul (2*z.2))).add ((moment_hasDerivAt k k x).const_mul (z.1^2))).add
      ((moment_hasDerivAt k v x).const_mul (2*z.1*z.2))).add ((moment_hasDerivAt v v x).const_mul (z.2^2))
    convert! d using 1
    dsimp [f,perturbedProfile]; ring
  have id := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a) (fun x _ => der x) (fc.intervalIntegrable _ _)
  have zero : primitiveArc g k v z 0=0 := by simp [primitiveArc,moment]
  simpa only [zero,sub_zero] using id.symm

private theorem arc_eq_diff {E Q R g k v : ℝ[X]} (z : ℝ × ℝ) (a b : ℝ)
    (dg : ∀ x, E.derivative.eval x=x*g.eval x) (dk : ∀ x, Q.derivative.eval x=x*k.eval x)
    (dv : ∀ x, R.derivative.eval x=x*v.eval x) :
    radialArc E Q R z a b=primitiveArc g k v z b-primitiveArc g k v z a := by
  let f := fun x : ℝ => x*(perturbedProfile g k v z x)^2
  have fc : Continuous f := by unfold f perturbedProfile; fun_prop
  have same : radialArc E Q R z a b=∫ x in a..b, f x := by
    apply intervalIntegral.integral_congr; intro x _
    dsimp [perturbedProfile,f]; rw [dg,dk,dv]
    rcases eq_or_ne x 0 with rfl|ne
    · simp
    · field_simp
  rw [same,primitiveArc_eq,primitiveArc_eq]
  have join := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (fc.intervalIntegrable 0 a) (fc.intervalIntegrable a b)
  exact eq_sub_of_add_eq' join

private theorem primitiveArc_hasDerivAt (g k v : ℝ[X]) {a s : ℝ → ℝ} {da : ℝ}
    (ad : HasDerivAt a da 0) (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => primitiveArc g k v (t,s t) (a t))
      ((a 0*g.eval (a 0)*g.eval (a 0))*da+2*moment g k (a 0)) 0 := by
  have part (G K : ℝ[X]) := (moment_hasDerivAt G K (a 0)).comp 0 ad
  have t := hasDerivAt_id (0:ℝ)
  have d := (((((part g g).add ((t.const_mul 2).mul (part g k))).add
    ((sd.const_mul 2).mul (part g v))).add ((t.pow 2).mul (part k k))).add
    (((t.const_mul 2).mul sd).mul (part k v))).add ((sd.pow 2).mul (part v v))
  simpa [primitiveArc,Function.comp_def,Pi.add_def,Pi.mul_def,Pi.pow_def,sz] using d

private theorem moment_variation {g Q k : ℝ[X]} (dk : ∀ x, Q.derivative.eval x=x*k.eval x) (b : ℝ) :
    2*moment g k b=radialVariation g Q b+g.eval b*Q.eval b-g.eval 0*Q.eval 0 := by
  have pc : Continuous (fun x : ℝ => (g*Q).derivative.eval x) := (g*Q).derivative.continuous
  have vc := (g*Q.derivative-g.derivative*Q).continuous
  have prod := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (fun x _ => (g*Q).hasDerivAt x)
    (pc.intervalIntegrable _ _)
  have sum := intervalIntegral.integral_add (μ := volume) (vc.intervalIntegrable 0 b) (pc.intervalIntegrable 0 b)
  have eq : (∫ x in (0:ℝ)..b, (g*Q.derivative-g.derivative*Q).eval x+(g*Q).derivative.eval x)=2*moment g k b := by
    rw [moment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    simp only [derivative_mul,eval_add,eval_sub,eval_mul,dk]; ring
  rw [← eq,sum,prod,eval_mul,eval_mul,radialVariation]; ring

theorem perturbedProfile_along (E Q R : ℝ[X]) {a s : ℝ → ℝ} {da : ℝ}
    (ad : HasDerivAt a da 0) (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => perturbedProfile E Q R (t,s t) (a t)) (E.derivative.eval (a 0)*da+Q.eval (a 0)) 0 := by
  have level := (((E.hasDerivAt _).comp 0 ad).add ((hasDerivAt_id (0:ℝ)).mul ((Q.hasDerivAt _).comp 0 ad))).add
    (sd.mul ((R.hasDerivAt _).comp 0 ad))
  simpa [perturbedProfile,Function.comp_def,Pi.add_def,Pi.mul_def,sz] using level

/-- Formula (moving-end) on an actual arc of the perturbed profile.
It allows moving critical starts and a second, first-order-flat seed.
The upper level is evaluated on the same moving endpoint. -/
theorem radialArc_moving_end {E Q R g k v : ℝ[X]} {a c s : ℝ → ℝ} {da dc : ℝ}
    (dg : ∀ x, E.derivative.eval x=x*g.eval x) (dk : ∀ x, Q.derivative.eval x=x*k.eval x)
    (dv : ∀ x, R.derivative.eval x=x*v.eval x) (ad : HasDerivAt a da 0) (cd : HasDerivAt c dc 0)
    (sd : HasDerivAt s 0 0) (sz : s 0=0) (start : g.eval (c 0)=0) :
    let level := fun t => perturbedProfile E Q R (t,s t) (a t)
    HasDerivAt (fun t => radialArc E Q R (t,s t) (c t) (a t))
      (radialVariation g Q (a 0)-radialVariation g Q (c 0)+g.eval (a 0)*deriv level 0) 0 := by
  dsimp only
  rw [(perturbedProfile_along E Q R ad sd sz).deriv,dg]
  have d := (primitiveArc_hasDerivAt g k v ad sd sz).sub (primitiveArc_hasDerivAt g k v cd sd sz)
  have funcs : (fun t => radialArc E Q R (t,s t) (c t) (a t))=
      (fun t => primitiveArc g k v (t,s t) (a t))-(fun t => primitiveArc g k v (t,s t) (c t)) :=
    funext fun t => arc_eq_diff _ _ _ dg dk dv
  rw [funcs]; convert d using 1
  rw [start, moment_variation dk, moment_variation dk, start]; ring

end SparseLienard
