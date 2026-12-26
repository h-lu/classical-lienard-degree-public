module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CanonicalHit

@[expose] public section

noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff

/-- Amplitude-normalized primitive when the original primitive is X²Q. -/
def atAmplitude (Q : ℝ[X]) (a : ℝ) : ℝ[X] :=
  C a * X^2 * Q.comp (C a * X)

@[simp] theorem eval_atAmplitude (Q : ℝ[X]) (a x : ℝ) :
    (atAmplitude Q a).eval x = a*x^2*Q.eval (a*x) := by simp [atAmplitude]

private theorem smooth_amplitude (Q : ℝ[X]) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (atAmplitude Q z.1) 1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (atAmplitude Q z.1) 1) z.2 0)
    simp only [field_x,eval_atAmplitude]
    have q : ContDiff ℝ ∞ Q.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) Q ∞)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (atAmplitude Q z.1) 1) z.2 1)
    simp only [field_y]
    fun_prop

/-- Explicit upper-to-lower harmonic flight at zero amplitude. -/
def harmonic_half (σ : ℝ) (unit : σ*σ = 1) : HalfFlight (field 0 1) σ 1 (-1) where
  time := Real.pi
  path := fun t => ![σ*Real.sin t,Real.cos t]
  time_pos := Real.pi_pos
  upper_pos := zero_lt_one
  lower_neg := by norm_num
  start := by ext i; fin_cases i <;> simp [axis]
  finish := by ext i; fin_cases i <;> simp [axis]
  side := by
    intro t ht
    change 0 < σ*(σ*Real.sin t)
    simpa [← mul_assoc,unit] using Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  solves := by
    intro t _
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · convert! ((Real.hasDerivAt_sin t).const_mul σ).hasDerivWithinAt using 1
      simp
    · convert! (Real.hasDerivAt_cos t).hasDerivWithinAt using 1
      simp [unit,← mul_assoc]

set_option maxHeartbeats 1200000 in
private theorem scale_half_amplitude {Q : ℝ[X]} {σ a b : ℝ} (ha : 0 < a)
    (H : HalfFlight (field (atAmplitude Q a) 1) σ 1 b) :
    Nonempty (HalfFlight (field (X^2*Q) 1) σ a (a*b)) := by
  refine ⟨⟨H.time,fun t => a • H.path t,H.time_pos,ha,
    mul_neg_of_pos_of_neg ha H.lower_neg,?_,?_,?_,?_⟩⟩
  · rw [H.start]; ext i; fin_cases i <;> simp [axis]
  · rw [H.finish]; ext i; fin_cases i <;> simp [axis]
  · intro t ht
    have raw := (H.solves t ht).const_smul a
    have velocity : σ • fieldValue (field (X^2*Q) 1) (a • H.path t) =
        a • (σ • fieldValue (field (atAmplitude Q a) 1) (H.path t)) := by
      ext i
      fin_cases i <;> simp <;> ring
    change HasDerivWithinAt (fun s => a • H.path s)
      (σ • fieldValue (field (X^2*Q) 1) (a • H.path t)) (Icc 0 H.time) t
    rw [velocity]
    exact raw
  · intro t ht
    change 0 < σ*(a*H.path t 0)
    rw [mul_left_comm]
    exact mul_pos ha (H.side t ht)

/-- Near zero the physical lower hit is the launch times a continuous
normalized hit with limiting value minus one. -/
theorem small_launch_normalization {P : ℝ[X]} (vanish : X^2 ∣ P) {σ : ℝ} (unit : σ*σ=1) :
    ∃ B : ℝ → ℝ, B 0 = -1 ∧ ContinuousAt B 0 ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), Nonempty (HalfFlight (field P 1) σ a (a*B a)) := by
  obtain ⟨Q,rfl⟩ := vanish
  have H : HalfFlight (field (atAmplitude Q 0) 1) σ 1 (-1) := by
    simpa only [atAmplitude,C_0,zero_mul] using harmonic_half σ unit
  have nz : σ ≠ 0 := fun e => by simp [e] at unit
  obtain ⟨B,_,b0,_,sb,_,flights⟩ := continue_half (fun a => field (atAmplitude Q a) 1)
    (smooth_amplitude Q) H nz (by simp) (by simp)
  have atOne : ContinuousAt (fun a : ℝ => (a,(1:ℝ))) 0 := (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun a => B (a,1),b0,sb.continuousAt.comp (f := fun a : ℝ => (a,(1:ℝ))) atOne,?_⟩
  filter_upwards [(atOne.tendsto.mono_left nhdsWithin_le_nhds).eventually flights,self_mem_nhdsWithin] with a flight pos
  obtain ⟨G,_⟩ := flight
  exact scale_half_amplitude pos G

/-- Every classical Liénard field with primitive divisible by X² has
genuine, transverse half-returns on both sides at all sufficiently small
positive launches. The existence has no reference-flight hypothesis. -/
theorem small_launch_halves {P : ℝ[X]} (vanish : X^2 ∣ P) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ σ ∈ ({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ a b) := by
  have side (σ : ℝ) (unit : σ*σ=1) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ a b) := by
    obtain ⟨B,_,_,near⟩ := small_launch_normalization vanish unit
    exact near.mono fun a hit => ⟨a*B a,hit⟩
  filter_upwards [side 1 (by norm_num),side (-1) (by norm_num)] with a r l σ mem
  rcases mem with eq|eq
  · subst σ; exact r
  · change σ = -1 at eq
    subst σ; exact l

end SparseLienard
