module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.LocalLaunch
public import SparseLienard.AnalyticReturn
public import SparseLienard.FiniteGap

@[expose] public section

/-! Canonical upper-axis first returns below an actual balanced launch. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target PlanarDynamics
open scoped Topology

theorem lowerHit_tendsto_zero {P : ℝ[X]} (divisible : X^2 ∣ P) {σ : ℝ} (unit : σ*σ=1) :
    Tendsto (lowerHit (field P 1) σ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,_,bc,near⟩ := small_launch_normalization divisible unit
  have lim : Tendsto (fun a : ℝ => a*B a) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def,id] using (continuousAt_id.mul bc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact lim.congr' (near.mono fun _ hit => (lowerHit_eq hit.some).symm)

/-- The output ordinate determined by a right flight followed by the reversal
of a left flight. Its physical domain consists of launches admitting such a pair. -/
def upperHit (X : PolynomialVectorField) (h : ℝ) : ℝ :=
  open Classical in
  if pair : ∃ k b, Nonempty (HalfFlight X 1 h b) ∧ Nonempty (HalfFlight X (-1) k b)
  then pair.choose else 0

theorem upperHit_eq {P : ℝ[X]} {ε h k b : ℝ} (divisible : X^2 ∣ P) (he : 0<ε)
    (R : HalfFlight (field P ε) 1 h b) (L : HalfFlight (field P ε) (-1) k b) :
    upperHit (field P ε) h=k := by
  classical
  have ex : ∃ v w, Nonempty (HalfFlight (field P ε) 1 h w) ∧ Nonempty (HalfFlight (field P ε) (-1) v w) :=
    ⟨k,b,⟨R⟩,⟨L⟩⟩
  rw [upperHit,dite_eq_left ex]
  obtain ⟨d,⟨R'⟩,⟨L'⟩⟩ := ex.choose_spec
  obtain rfl := (R.unique_hit R').2
  exact le_antisymm (le_of_not_gt fun lt => (L.lower_lt_of_launch L' he (by norm_num) divisible lt).false)
    (le_of_not_gt fun lt => (L'.lower_lt_of_launch L he (by norm_num) divisible lt).false)

/-- Every launch below a finite balanced reference has a full physical
first return when the two half-flight domains cover that interval. The
return displacement has the opposite sign to the difference of lower hits. -/
theorem full_return_below_balance {P : ℝ[X]} {D h b : ℝ} (divisible : X^2 ∣ P)
    (R : HalfFlight (field P 1) 1 D b) (L : HalfFlight (field P 1) (-1) D b)
    (domain : ∀ x ∈ Ioc 0 D, ∀ σ ∈ ({(1:ℝ),-1}:Set ℝ), ∃ u, Nonempty (HalfFlight (field P 1) σ x u))
    (height : h ∈ Ioo 0 D) :
    let X := field P 1
    let k := upperHit X h
    let gap := lowerHit X 1 h-lowerHit X (-1) h
    k ∈ Ioo 0 D ∧ (h<k ↔ gap<0) ∧ (k<h ↔ 0<gap) ∧
      ∃ T, ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 T) ∧
        γ 0=axis h ∧ γ T=axis k ∧ IsFirstReturn γ upperAxis T := by
  let X := field P 1
  have zero : P.eval 0=0 := by obtain ⟨Q,eq⟩ := divisible; simp [eq]
  have hl : h ∈ Ioc 0 D := ⟨height.1,height.2.le⟩
  have flight (x : ℝ) (hx : x ∈ Ioc 0 D) (σ : ℝ) (hs : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
      Nonempty (HalfFlight X σ x (lowerHit X σ x)) := by
    obtain ⟨z,⟨G⟩⟩ := domain x hx σ hs
    rw [lowerHit_eq G]; exact ⟨G⟩
  let H := (flight h hl 1 (by simp)).some
  have anti : StrictAntiOn (lowerHit X (-1)) (Ioc 0 D) := fun x hx y hy lt =>
    (flight x hx (-1) (by simp)).some.lower_lt_of_launch (flight y hy (-1) (by simp)).some
      zero_lt_one (by norm_num) divisible lt
  have above : b < lowerHit X 1 h := H.lower_lt_of_launch R zero_lt_one (by norm_num) divisible height.2
  have close := (lowerHit_tendsto_zero divisible (σ := -1) (by norm_num)).eventually (Ioi_mem_nhds H.lower_neg)
  have ltD : ∀ᶠ x in 𝓝[>] (0:ℝ), x<D := (show ∀ᶠ x in 𝓝 (0:ℝ), x<D from Iio_mem_nhds R.upper_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,wp,small,low⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and (ltD.and close)).exists
  have cont : ContinuousOn (lowerHit X (-1)) (Icc w D) := fun x hx =>
    (analytic_lowerHit zero (by norm_num) (flight x ⟨wp.trans_le hx.1,hx.2⟩ (-1) (by simp)).some).continuousAt.continuousWithinAt
  have last : lowerHit X (-1) D=b := lowerHit_eq L
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc' small.le cont (show lowerHit X 1 h ∈ Icc (lowerHit X (-1) D) (lowerHit X (-1) w) from
    ⟨last ▸ above.le,low.le⟩)
  have pos : 0<k := wp.trans_le hk.1
  have kD : k<D := hk.2.lt_of_ne (fun e => above.ne (last.symm.trans (e ▸ eq)))
  have mem : k ∈ Ioc 0 D := ⟨pos,kD.le⟩
  have G := (flight k mem (-1) (by simp)).some
  rw [eq] at G
  have kr := upperHit_eq divisible zero_lt_one H G
  dsimp only
  rw [kr]
  refine ⟨⟨pos,kD⟩,?_,?_,?_⟩
  · rw [sub_neg,← eq]; exact (anti.lt_iff_gt mem hl).symm
  · rw [sub_pos,← eq]; exact (anti.lt_iff_gt hl mem).symm
  · obtain ⟨γ,ode,start,finish,first,_⟩ := join_halves H G
    exact ⟨_,γ,ode,start,finish,first⟩

end SparseLienard
