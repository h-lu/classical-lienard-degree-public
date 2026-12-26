module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldShape
public import SparseLienard.R48FoldSelection

@[expose] public section

/-! Coordinates dual to the two limiting shape functionals. In these
coordinates both pairs of finite physical residual faces have strict signs. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Filter
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential normalized foldEpsilon deficit
set_option maxHeartbeats 650000

def calibratedControls (P : ℝ[X]) (d : ℕ) (z q a b : ℝ) : Controls :=
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  let first := radialVariation g (X^(d+1)) z-radialVariation g (X^(d+1)) 1
  let second := radialVariation g (tangent d) z-radialVariation g (tangent d) 1
  let seed : Controls := (0,-P.coeff (d-1),0)
  let v := (b-actionCoefficient P d seed z-a*first)/second
  (q,-P.coeff (d-1)+a-v,v)

theorem calibrated_functionals (P : ℝ[X]) {d : ℕ} (hd : 2≤d) (cp : 0<P.leadingCoeff)
    {z : ℝ} (zp : 1<z) (q a b : ℝ) :
    let w := calibratedControls P d z q a b
    P.coeff (d-1)+w.2.1+w.2.2=a ∧ actionCoefficient P d w z=b := by
  let w₀ : Controls := (0,-P.coeff (d-1),0)
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  let x := radialVariation g (X^(d+1)) z-radialVariation g (X^(d+1)) 1
  let y := radialVariation g (tangent d) z-radialVariation g (tangent d) 1
  have yn : y≠0 := (tangent_action_pos hd cp zp).ne'
  let v := (b-actionCoefficient P d w₀ z-a*x)/y
  constructor
  · change P.coeff (d-1)+(-P.coeff (d-1)+a-v)+v=a; ring
  · change actionCoefficient P d (q,-P.coeff (d-1)+a-v,v) z=b
    have eq : actionCoefficient P d (q,-P.coeff (d-1)+a-v,v) z=actionCoefficient P d (shear w₀ a v) z := by
      dsimp [shear,w₀,actionCoefficient,oddJet]; simp only [zero_add]
    rw [eq,shear_action]
    change actionCoefficient P d w₀ z+a*x+v*y=b
    rw [show v*y=b-actionCoefficient P d w₀ z-a*x from div_mul_cancel₀ _ yn]; ring

/-- Compactness bounds the actual polynomial coefficients in the tilted box,
including the seed interval. The outer coefficients are affine in (a,b). -/
theorem calibrated_bounded (P : ℝ[X]) (d : ℕ) (z lo hi r : ℝ) :
    ∃ M : ℝ, ∀ q∈Icc lo hi, ∀ a∈Icc (-r) r, ∀ b∈Icc (-r) r,
      calibratedControls P d z q a b∈controlBox lo hi M := by
  let f := fun y : ℝ × ℝ => |(calibratedControls P d z 0 y.1 y.2).2.1|+|(calibratedControls P d z 0 y.1 y.2).2.2|
  have cont : Continuous f := by dsimp only [f,calibratedControls]; fun_prop
  let K := Icc (-r) r ×ˢ Icc (-r) r
  obtain ⟨M,bound⟩ := ((isCompact_Icc.prod isCompact_Icc : IsCompact K).image cont).bddAbove
  refine ⟨M,?_⟩
  intro q hq a ha b hb
  have both : f (a,b)≤M := bound (mem_image_of_mem f (show (a,b)∈K from ⟨ha,hb⟩))
  let w := calibratedControls P d z q a b
  change |w.2.1|+|w.2.2|≤M at both
  exact ⟨hq,abs_le.mp (by linarith only [both,abs_nonneg w.2.2]),abs_le.mp (by linarith only [both,abs_nonneg w.2.1])⟩

attribute [local irreducible] calibratedControls crest actionCoefficient radialVariation OuterPair.logResidual

/-- The finite M2 and M3 face signs follow at a common scale on the
same coefficient box. The M1 seed coefficient is free throughout. -/
theorem calibrated_physical_box {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi s : ℝ)
    {H r : ℝ} (hp : 0<H) (rp : 0<r) :
    ∃ z₀>1, crest d P.leadingCoeff z₀=0 ∧ ∃ δ>0, ∃ M l e : ℝ, 1<l ∧ l<e ∧
      ∀ᶠ R : ℝ in atTop, ∀ q∈Icc lo hi, ∀ a∈Icc (-r) r, ∀ b∈Icc (-r) r,
        let w := calibratedControls P d z₀ q a b
        let F := normalized P d m R w
        let ε := foldEpsilon d R
        w∈controlBox lo hi M ∧ ∃ B : OuterPair F ε H (s/R^d), B.RegularOn l e ∧
          δ<turnPotential F ε 1 B.plus.reference-turnPotential F ε 1 B.plus.upper ∧
          δ<turnPotential F ε (-1) B.minus.reference-turnPotential F ε (-1) B.minus.upper ∧
          |(B.plus.reference-B.minus.reference)*R/2-a|<r/2 ∧ |B.logResidual R-b|<r/2 := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  obtain ⟨z₀,hz,zero,_⟩ := crest_zero_in_cuts (by omega : 1≤d) cp D
  have one := D.beyond.trans hz.1
  obtain ⟨M,bounded⟩ := calibrated_bounded P d z₀ lo hi r
  obtain ⟨D',z',hz',zero',gap,uniform⟩ := uniform_outer_residuals dvd degree cp ed mm md lo hi M s hp
  have same := (crest_falls (by omega : 1≤d) cp).injOn (show z'∈Ici 1 from (D'.beyond.trans hz'.1).le)
    (show z₀∈Ici 1 from one.le) (zero'.trans zero.symm)
  subst z'
  refine ⟨z₀,one,zero,D'.gap,gap,M,D'.left,D'.right,D'.beyond,D'.interval,?_⟩
  filter_upwards [uniform (r/2) (half_pos rp),eventually_gt_atTop (0:ℝ),
    tendsto_inv_atTop_zero.eventually (regular_radial_crest (m := m) (by omega : 1≤d) cp lo hi M 1 D'),
    tendsto_inv_atTop_zero.eventually (regular_radial_crest (m := m) (by omega : 1≤d) cp lo hi M (-1) D')] with R all large posC negC
  intro q hq a ha b hb
  let w := calibratedControls P d z₀ q a b
  have inside := bounded q hq a ha b hb
  obtain ⟨B,lp,lm,ge,first,second⟩ := all w inside
  obtain ⟨f,g⟩ := calibrated_functionals P (by omega : 2≤d) cp one q a b
  change P.coeff (d-1)+w.2.1+w.2.2=a at f
  change actionCoefficient P d w z₀=b at g
  rw [f] at first
  rw [g] at second
  exact ⟨inside,B,⟨lp,lm,regular_on_cut degree md ed large w (.inl rfl) D' (posC w inside).some,
    regular_on_cut degree md ed large w (.inr rfl) D' (negC w inside).some⟩,ge.1,ge.2,first,second⟩

end SparseLienard.R48Fold
