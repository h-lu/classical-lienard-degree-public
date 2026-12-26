module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalMultiplier
public import SparseLienard.Coefficients

@[expose] public section

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target Polynomial
open scoped Topology ContDiff

private theorem nearby_halves {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (P : A → ℝ[X]) (zero : ∀ q, (P q).eval 0 = 0)
    (sm : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2))
    {p : A} {σ a b : ℝ} (nz : σ ≠ 0) (H : HalfFlight (field (P p) 1) σ a b) :
    let F := fun q => field (P q) 1
    ContDiffAt ℝ 1 (fun z : A × ℝ => lowerHit (F z.1) σ z.2) (p,a) ∧
    ∀ᶠ z : A × ℝ in 𝓝 (p,a), Nonempty (HalfFlight (F z.1) σ z.2 (lowerHit (F z.1) σ z.2)) := by
  let F := fun q => field (P q) 1
  have dep : fieldValue (F p) (axis a) 0 ≠ 0 := by simp [F,zero,H.upper_pos.ne']
  have arr : fieldValue (F p) (axis b) 0 ≠ 0 := by simp [F,zero,H.lower_neg.ne]
  refine ⟨smooth_lowerHit F sm H nz dep arr,?_⟩
  obtain ⟨_,_,_,_,_,_,near⟩ := continue_half F sm H nz dep arr
  filter_upwards [near] with z hz
  obtain ⟨K,_⟩ := hz
  rw [lowerHit_eq K]
  exact ⟨K⟩

private theorem deriv_gap {P : ℝ[X]} (zero : P.eval 0 = 0) {s b c : ℝ}
    (r : HalfFlight (field P 1) 1 s b) (l : HalfFlight (field P 1) (-1) s c) :
    deriv (fun h => lowerHit (field P 1) 1 h - lowerHit (field P 1) (-1) h) s =
      deriv (lowerHit (field P 1) 1) s - deriv (lowerHit (field P 1) (-1)) s := by
  obtain ⟨_,_,_,dr,_⟩ := actual_half_germ zero one_ne_zero r
  obtain ⟨_,_,_,dl,_⟩ := actual_half_germ zero (neg_ne_zero.mpr one_ne_zero) l
  exact deriv_fun_sub (dr.differentiableAt (by simp)) (dl.differentiableAt (by simp))

/-- The orbit image in each specified open window is labelled by its only
upper-axis point. The records at exact and regular coefficients use the
same window endpoints. -/
def MarkedOrbitsIn {n : ℕ} (lo hi : Fin n → ℝ) (property : Set Plane → Prop) : Prop :=
  ∃ O : Fin n → Set Plane, Function.Injective O ∧ ∀ i, property (O i) ∧
    ∃ y∈Ioo (lo i) (hi i), O i∩upperAxis={axis y}

/-- A finite collection of simple physical matches persists simultaneously
for every parameter in one neighborhood of a smooth polynomial family. -/
theorem persist_simple_matches_in {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A] (P : A → ℝ[X]) (zero : ∀ q, (P q).eval 0 = 0)
    (sm : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2)) (p : A)
    {n : ℕ} (s b lo hi : Fin n → ℝ) (inside : ∀ i, s i∈Ioo (lo i) (hi i)) (distinct : Function.Injective s)
    (r : ∀ i, HalfFlight (field (P p) 1) 1 (s i) (b i))
    (l : ∀ i, HalfFlight (field (P p) 1) (-1) (s i) (b i))
    (simple : ∀ i, deriv (lowerHit (field (P p) 1) 1) (s i) ≠
      deriv (lowerHit (field (P p) 1) (-1)) (s i)) :
    ∀ᶠ q in 𝓝 p, MarkedOrbitsIn lo hi (HyperbolicLimitCycle (field (P q) 1)) := by
  let F := fun q => field (P q) 1
  let gap := fun z : A × ℝ => lowerHit (F z.1) 1 z.2 - lowerHit (F z.1) (-1) z.2
  have right i := nearby_halves P zero sm one_ne_zero (r i)
  have left i := nearby_halves P zero sm (neg_ne_zero.mpr one_ne_zero) (l i)
  have dz i : ContDiffAt ℝ 1 gap (p,s i) := (right i).1.sub (left i).1
  have matchAt i : gap (p,s i) = 0 := sub_eq_zero.mpr ((lowerHit_eq (r i)).trans (lowerHit_eq (l i)).symm)
  have regular i : deriv (fun t => gap (p,t)) (s i) ≠ 0 := by
    rw [show deriv (fun t => gap (p,t)) (s i) = _ from deriv_gap (zero p) (r i) (l i)]
    exact sub_ne_zero.mpr (simple i)
  obtain ⟨U,z,op,base,branches,inj,roots⟩ :=
    PlanarDynamics.exists_contDiffOn_simpleZero_branches gap p s distinct dz matchAt regular
  have graph i : Tendsto (fun q => (q,z i q)) (𝓝 p) (𝓝 (p,s i)) := by
    simpa only [id_eq,(branches i).1] using
      (continuousAt_id.prodMk ((branches i).2.continuousOn.continuousAt (op.mem_nhds base))).tendsto
  have nears i := (graph i).eventually ((right i).2.and (left i).2)
  have stays (i : Fin n) := ((continuous_snd.tendsto _).comp (graph i)).eventually
    (Ioo_mem_nhds (inside i).1 (inside i).2)
  filter_upwards [op.mem_nhds base,eventually_all.2 nears,eventually_all.2 stays] with q hq both loc
  have each (i : Fin n) : ∃ O, HyperbolicLimitCycle (F q) O ∧ O ∩ upperAxis = {axis (z i q)} := by
    obtain ⟨⟨H⟩,leftFlight⟩ := both i
    have matchHit := sub_eq_zero.mp (roots q hq i).1
    rw [← matchHit] at leftFlight
    obtain ⟨K⟩ := leftFlight
    have simpleHere : deriv (lowerHit (F q) 1) (z i q) ≠ deriv (lowerHit (F q) (-1)) (z i q) := by
      have D := deriv_gap (zero q) H K
      exact sub_ne_zero.mp (D ▸ (roots q hq i).2)
    obtain ⟨β,_,_,hit,_,hyper⟩ := multiplier_of_actual_halves (zero q) H K
    exact ⟨range β,hyper simpleHere,hit⟩
  choose O hyper hit using each
  refine ⟨O,?_,fun i => ⟨hyper i,z i q,loc i,hit i⟩⟩
  intro i j eq
  have sections := congrArg (fun S : Set Plane => S ∩ upperAxis) eq
  exact inj q hq (axis_injective (singleton_injective ((hit i).symm.trans (sections.trans (hit j)))))

/-- A finite collection of simple physical matches persists simultaneously
for every parameter in one neighborhood of a smooth polynomial family. -/
theorem persist_simple_matches {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A] (P : A → ℝ[X]) (zero : ∀ q, (P q).eval 0 = 0)
    (sm : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2)) (p : A)
    {n : ℕ} (s b : Fin n → ℝ) (distinct : Function.Injective s)
    (r : ∀ i, HalfFlight (field (P p) 1) 1 (s i) (b i))
    (l : ∀ i, HalfFlight (field (P p) 1) (-1) (s i) (b i))
    (simple : ∀ i, deriv (lowerHit (field (P p) 1) 1) (s i) ≠
      deriv (lowerHit (field (P p) 1) (-1)) (s i)) :
    ∀ᶠ q in 𝓝 p, hasCycles (P q) n := by
  have marked := persist_simple_matches_in P zero sm p s b (fun i => s i-1) (fun i => s i+1)
    (fun i => ⟨sub_one_lt _,lt_add_one _⟩) distinct r l simple
  filter_upwards [marked] with q marks
  obtain ⟨O,injective,all⟩ := marks
  exact ⟨O,injective,fun i => (all i).1⟩

theorem smooth_coefficient_field (S : Finset ℕ) :
    ContDiff ℝ ∞ (fun z : (S → ℝ) × Plane => fieldValue (field (primitive S z.1) 1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : (S → ℝ) × Plane => fieldValue (field (primitive S z.1) 1) z.2 0)
    simp only [field_x,primitive,eval_finsetSum,eval_monomial]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : (S → ℝ) × Plane => fieldValue (field (primitive S z.1) 1) z.2 1)
    simp only [field_y]
    fun_prop

/-- A single simple matched field with nonzero coefficients realizes the
same number of actual hyperbolic cycles on a nonempty open coefficient set
with exactly the original support. -/
theorem openRealization_of_simple_matches (S : Finset ℕ) (zero : 0 ∉ S) (c : S → ℝ)
    (nonzero : ∀ i, c i ≠ 0) {n : ℕ} (s b : Fin n → ℝ) (distinct : Function.Injective s)
    (r : ∀ i, HalfFlight (field (primitive S c) 1) 1 (s i) (b i))
    (l : ∀ i, HalfFlight (field (primitive S c) 1) (-1) (s i) (b i))
    (simple : ∀ i, deriv (lowerHit (field (primitive S c) 1) 1) (s i) ≠
      deriv (lowerHit (field (primitive S c) 1) (-1)) (s i)) : openRealization S n := by
  have vanish (u : S → ℝ) : (primitive S u).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_primitive,dite_eq_right]; simp [zero]
  have cycles := persist_simple_matches (primitive S) vanish (smooth_coefficient_field S) c s b distinct r l simple
  have nz := (open_nonzero_coefficients S).mem_nhds nonzero
  obtain ⟨U,good,op,base⟩ := mem_nhds_iff.mp (cycles.and nz)
  exact ⟨U,op,⟨c,base⟩,fun u hu => ⟨support_primitive S u (good hu).2,(good hu).1⟩⟩

end SparseLienard
