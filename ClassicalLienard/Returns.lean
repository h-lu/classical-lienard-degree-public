module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Coefficients
public import SparseLienard.CompactBrackets

@[expose] public section

/-! Physical sign brackets for the classical coefficient space. The
perturbation used here is precisely `F + a X`; the input may already
have a nonzero linear coefficient. -/
noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target MeasureTheory
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit

def displacement (P : ℝ[X]) (h : ℝ) :=
  lowerHit (field P 1) (-1) h - lowerHit (field P 1) 1 h

def Bilateral (P : ℝ[X]) (h : ℝ) : Prop :=
  ∀ σ ∈ ({(1 : ℝ), -1} : Set ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ h b)

def tilt (P : ℝ[X]) (a : ℝ) := P + C a * X

@[simp] theorem tilt_zero (P : ℝ[X]) : tilt P 0 = P := by simp [tilt]

@[simp] theorem tilt_eval_zero (P : ℝ[X]) (a : ℝ) : (tilt P a).eval 0 = P.eval 0 := by simp [tilt]

theorem tilt_coeff {n : ℕ} (hn : n ≠ 1) (P : ℝ[X]) (a : ℝ) :
    (tilt P a).coeff n = P.coeff n := by simp [tilt, coeff_X, Ne.symm hn]

theorem tilt_degree {P : ℝ[X]} (hp : 1 < P.natDegree) (a : ℝ) :
    (tilt P a).natDegree = P.natDegree := by
  apply natDegree_add_eq_left_of_natDegree_lt
  exact (natDegree_C_mul_le a X).trans_lt ((natDegree_X (R := ℝ)).symm ▸ hp)

/-- Displacement zero closes the two genuine flights. A simple zero
has multiplier different from one and its orbit is isolated. -/
theorem cycle_of_displacement_zero {P : ℝ[X]} {h : ℝ} (zero : P.eval 0 = 0)
    (flies : Bilateral P h) (root : displacement P h = 0)
    (simple : deriv (displacement P) h ≠ 0) :
    ∃ γ : ℝ → Plane, ∃ T, PeriodicSolution (field P 1) γ T ∧
      range γ ∩ upperAxis = {axis h} ∧
      Real.exp (∫ t in (0:ℝ)..T, -P.derivative.eval (γ t 0)) ≠ 1 ∧
      HyperbolicLimitCycle (field P 1) (range γ) := by
  obtain ⟨b, ⟨right⟩⟩ := flies 1 (by simp)
  obtain ⟨b', ⟨left⟩⟩ := flies (-1) (by simp)
  have hits : b' = b := (lowerHit_eq left).symm.trans ((sub_eq_zero.mp root).trans (lowerHit_eq right))
  subst b'
  have dl := (actual_half_germ zero (by norm_num) left).choose_spec.2.2.1.differentiableAt (by simp)
  have dr := (actual_half_germ zero one_ne_zero right).choose_spec.2.2.1.differentiableAt (by simp)
  have unequal : deriv (lowerHit (field P 1) 1) h ≠ deriv (lowerHit (field P 1) (-1)) h := by
    intro eq
    apply simple
    change deriv (fun y => lowerHit (field P 1) (-1) y - lowerHit (field P 1) 1 y) h = 0
    rw [deriv_fun_sub dl dr, eq, sub_self]
  obtain ⟨γ, sol, _, mark, ratio, hyper⟩ := multiplier_of_actual_halves zero right left
  refine ⟨γ, _, sol, mark, ?_, hyper unequal⟩
  simp only [divergence_field] at ratio
  rw [ratio]
  exact fun eq => unequal ((div_eq_one_iff_eq (actual_half_deriv_ne_zero zero (by norm_num) left)).mp eq)

/-- Joint differentiability in the genuine return domain gives a
strictly negative derivative with respect to the linear coefficient. -/
theorem tilt_displacement_deriv_neg {P : ℝ[X]} {a h : ℝ} (zero : P.eval 0 = 0)
    (flies : Bilateral (tilt P a) h) : deriv (fun b => displacement (tilt P b) h) a < 0 := by
  have smooth := affine_field_smooth P X 1
  have half {σ v : ℝ} (nz : σ ≠ 0) (F : HalfFlight (field (tilt P a) 1) σ h v) :
      DifferentiableAt ℝ (fun b => lowerHit (field (tilt P b) 1) σ h) a := by
    have germ := smooth_lowerHit (fun b => field (tilt P b) 1) smooth F nz
      (by simp [zero,F.upper_pos.ne']) (by simp [zero,F.lower_neg.ne])
    exact (germ.comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  obtain ⟨r, ⟨right⟩⟩ := flies 1 (by simp)
  obtain ⟨l, ⟨left⟩⟩ := flies (-1) (by simp)
  have rotates (x : ℝ) (nz : x ≠ 0) : 0 < x * (X : ℝ[X]).eval x := by simpa using mul_self_pos.mpr nz
  have dp := right.parameter_derivative_sign (tilt_eval_zero P a |>.trans zero) zero_lt_one (by norm_num) rotates
  have dm := left.parameter_derivative_sign (tilt_eval_zero P a |>.trans zero) zero_lt_one (by norm_num) rotates
  change 0 < 1 * deriv (fun b => lowerHit (field (tilt P b) 1) 1 h) a at dp
  change 0 < -1 * deriv (fun b => lowerHit (field (tilt P b) 1) (-1) h) a at dm
  change deriv (fun b => lowerHit (field (tilt P b) 1) (-1) h -
    lowerHit (field (tilt P b) 1) 1 h) a < 0
  rw [deriv_fun_sub (half (by norm_num) left) (half one_ne_zero right)]
  linarith

/-- The three conditions include existence of the actual returns everywhere
between the endpoints. `lowerHit` has a default value outside its domain. -/
structure Windows (P : ℝ[X]) (k : ℕ) where
  lo : Fin k → ℝ
  hi : Fin k → ℝ
  span : ∀ i, lo i ≤ hi i
  ordered : ∀ i j, i < j → hi i ≤ lo j
  flights : ∀ i h, h ∈ Icc (lo i) (hi i) → Bilateral P h
  signs : ∀ i, displacement P (lo i) * displacement P (hi i) < 0

theorem displacement_continuousOn {P : ℝ[X]} (zero : P.eval 0 = 0) {K : Set ℝ}
    (flies : ∀ h ∈ K, Bilateral P h) : ContinuousOn (displacement P) K := by
  intro h hh
  have cont {σ : ℝ} (s : σ ∈ ({(1:ℝ),-1} : Set ℝ)) (nz : σ ≠ 0) :
      ContinuousAt (lowerHit (field P 1) σ) h := by
    obtain ⟨_, ⟨F⟩⟩ := flies h hh σ s
    exact (actual_half_germ zero nz F).choose_spec.2.2.1.continuousAt
  exact ((cont (by simp) (by norm_num) : ContinuousAt (lowerHit (field P 1) (-1)) h).sub
    (cont (by simp) one_ne_zero)).continuousWithinAt

theorem Windows.root {P : ℝ[X]} {k : ℕ} (W : Windows P k) (zero : P.eval 0 = 0) (i : Fin k) :
    ∃ h ∈ Ioo (W.lo i) (W.hi i), ∃ b, Nonempty (HalfFlight (field P 1) 1 h b) ∧
      Nonempty (HalfFlight (field P 1) (-1) h b) := by
  have cont := displacement_continuousOn zero (W.flights i)
  have strict := W.signs i
  have root : (0 : ℝ) ∈ displacement P '' Icc (W.lo i) (W.hi i) := by
    rcases mul_neg_iff.mp strict with ⟨l,r⟩ | ⟨l,r⟩
    · exact intermediate_value_Icc' (W.span i) cont ⟨r.le,l.le⟩
    · exact intermediate_value_Icc (W.span i) cont ⟨l.le,r.le⟩
  obtain ⟨h, inside, eq⟩ := root
  have hl : W.lo i ≠ h := fun e => by rw [e,eq,zero_mul] at strict; exact strict.false
  have hr : h ≠ W.hi i := fun e => by rw [← e,eq,mul_zero] at strict; exact strict.false
  obtain ⟨b, ⟨r⟩⟩ := W.flights i h inside 1 (by simp)
  obtain ⟨v, ⟨l⟩⟩ := W.flights i h inside (-1) (by simp)
  have same : v = b := (lowerHit_eq l).symm.trans ((sub_eq_zero.mp eq).trans (lowerHit_eq r))
  exact ⟨h, ⟨lt_of_le_of_ne inside.1 hl,lt_of_le_of_ne inside.2 hr⟩, b, ⟨r⟩, same ▸ ⟨l⟩⟩

theorem Windows.persist_family {P : ℝ[X]} {k : ℕ} (W : Windows P k) (zero : P.eval 0=0)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (family : A → ℝ[X]) (p : A) (base : family p=P)
    (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (family z.1) 1) z.2)) :
    ∀ᶠ a in 𝓝 p, ∃ V : Windows (family a) k, V.lo = W.lo ∧ V.hi = W.hi := by
  let F := fun a => field (family a) 1
  have cont {h : ℝ} (flies : Bilateral P h) : ContinuousAt (fun a => displacement (family a) h) p := by
    have side {σ : ℝ} (s : σ ∈ ({(1:ℝ),-1} : Set ℝ)) (nz : σ ≠ 0) :
        ContinuousAt (fun a => lowerHit (F a) σ h) p := by
      obtain ⟨b, ⟨G⟩⟩ := flies σ s
      have H : HalfFlight (F p) σ h b := by simpa [F,base] using G
      exact continuous_lowerHit_parameter F smooth H nz (by simp [F,base,zero,G.upper_pos.ne'])
        (by simp [F,base,zero,G.lower_neg.ne])
    exact (side (by simp) (by norm_num) : ContinuousAt (fun a => lowerHit (F a) (-1) h) p).sub
      (side (by simp) one_ne_zero)
  have each (i : Fin k) : ∀ᶠ a in 𝓝 p,
      (∀ h ∈ Icc (W.lo i) (W.hi i), Bilateral (family a) h) ∧
      displacement (family a) (W.lo i) * displacement (family a) (W.hi i) < 0 := by
    have side {σ : ℝ} (s : σ ∈ ({(1:ℝ),-1} : Set ℝ)) (nz : σ ≠ 0) :=
      compact_flight_neighborhood family 1 smooth p (by simpa only [base] using zero) isCompact_Icc nz
        (fun y hy => by simpa only [base] using W.flights i y hy σ s)
    have left := cont (W.flights i _ (left_mem_Icc.mpr (W.span i)))
    have right := cont (W.flights i _ (right_mem_Icc.mpr (W.span i)))
    have atBase : displacement (family p) (W.lo i) * displacement (family p) (W.hi i) < 0 := by
      simpa only [base] using W.signs i
    have stable := (left.mul right).eventually_lt (continuousAt_const (y := (0:ℝ))) atBase
    filter_upwards [side (σ := 1) (by simp) one_ne_zero, side (σ := -1) (by simp) (by norm_num),
      stable] with a r l sign
    refine ⟨fun y hy σ s => ?_, sign⟩
    rcases s with e | e
    · subst σ; exact r y hy
    · change σ = -1 at e; subst σ; exact l y hy
  filter_upwards [eventually_all.mpr each] with a ha
  exact ⟨⟨W.lo, W.hi, W.span, W.ordered, fun i => (ha i).1, fun i => (ha i).2⟩, rfl, rfl⟩

theorem Windows.persist_tilt {P : ℝ[X]} {k : ℕ} (W : Windows P k) (zero : P.eval 0 = 0) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∃ V : Windows (tilt P a) k, V.lo = W.lo ∧ V.hi = W.hi :=
  W.persist_family zero (tilt P) 0 (tilt_zero P) (affine_field_smooth P X 1)

/-- An arbitrarily small single tilt yields simple physical matches
in all windows. Their heights remain in their original intervals. -/
theorem Windows.regular_tilt {P : ℝ[X]} {k : ℕ} (W : Windows P k) (zero : P.eval 0 = 0)
    {U : Set ℝ} (near : U ∈ 𝓝 0) :
    ∃ a ∈ U, ∃ h b : Fin k → ℝ, StrictMono h ∧ ∀ i, h i ∈ Ioo (W.lo i) (W.hi i) ∧
      Nonempty (HalfFlight (field (tilt P a) 1) 1 (h i) (b i)) ∧
      Nonempty (HalfFlight (field (tilt P a) 1) (-1) (h i) (b i)) ∧
      deriv (lowerHit (field (tilt P a) 1) 1) (h i) ≠ deriv (lowerHit (field (tilt P a) 1) (-1)) (h i) := by
  have reg := ae_simple_physical_matches (P := P) (Q := X) (ε := 1) zero_lt_one zero (by simp)
    (fun x nz => by simpa using mul_self_pos.mpr nz)
  obtain ⟨V, sub, op, base⟩ := mem_nhds_iff.mp (Filter.inter_mem near (W.persist_tilt zero))
  obtain ⟨a, ha, simple⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (op.measure_pos volume ⟨0,base⟩).ne' (ae_restrict_of_ae reg)
  obtain ⟨inU, W', lo, hi⟩ := sub ha
  have pz : (tilt P a).eval 0 = 0 := by simpa using zero
  choose h loc b right left using W'.root pz
  simp only [lo,hi] at loc
  exact ⟨a, inU, h, b, fun i j ij => ((loc i).2.trans_le (W.ordered i j ij)).trans (loc j).1,
    fun i => ⟨loc i, right i, left i, simple _ _ (right i).some (left i).some⟩⟩

theorem Windows.openCycles {P : ℝ[X]} {n k : ℕ} (W : Windows P k) (zero : P.eval 0 = 0)
    (hn : 2 ≤ n) (degree : P.natDegree = n) (top : P.coeff n ≠ 0) : OpenCycles n k := by
  obtain ⟨a, _, h, b, ord, good⟩ := W.regular_tilt zero (U := univ) univ_mem
  exact openCycles_of_matches (by simpa using zero) ((tilt_degree (degree ▸ hn) a).trans degree)
    (by rwa [tilt_coeff (by omega : n ≠ 1)]) h b ord.injective
    (fun i => (good i).2.1.some) (fun i => (good i).2.2.1.some) (fun i => (good i).2.2.2)

end ClassicalLienard
