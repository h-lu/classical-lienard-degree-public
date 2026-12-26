module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalPolynomialFamily
public import SparseLienard.VaryingOrdinary
public import SparseLienard.PolynomialDepth

@[expose] public section

/-! Continuity of three different physical ordinates under a compactly
convergent polynomial family with a shared power tail: the finite first
hit, the infinite-launch limit, and the incoming intercept at a fixed height. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology

theorem specialize_uniform_on_compact (F : ℝ[X][X]) (σ : ℝ) (K : Set ℝ) (compact : IsCompact K)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ} (ul : Tendsto u l (𝓝 0)) :
    TendstoUniformlyOn (fun i x => (specialize F (u i)).eval (σ*x)) (fun x => (specialize F 0).eval (σ*x)) l K := by
  have coord : Continuous (fun z : ℝ × ℝ => (z.1,σ*z.2)) := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have value := (specialize_smooth F).continuous.comp coord
  have base : Continuous (fun z : ℝ × ℝ => (specialize F 0).eval (σ*z.2)) :=
    (specialize F 0).continuous.comp (continuous_const.mul continuous_snd)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ dp
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ x∈K, dist ((specialize F 0).eval (σ*x)) ((specialize F t).eval (σ*x))<δ := by
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    exact (base.dist value).continuousAt.eventually_lt continuousAt_const (by simpa using dp)
  exact ul.eventually near

theorem polynomial_family_ordinary_limit (F : ℝ[X][X]) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ} (ul : Tendsto u l (𝓝 0)) {ε σ c d K : ℝ} (he : 0<ε) (unit : σ*σ=1)
    (cp : 0<c) (dp : 2<d) (base : X^2∣specialize F 0) (divs : ∀ i, X^2∣specialize F (u i))
    (tail : ∀ x≥K, c*x^d≤(specialize F 0).eval (σ*x))
    (tails : ∀ i, ∀ x≥K, c*x^d≤(specialize F (u i)).eval (σ*x)) :
    Tendsto (fun i => ordinaryLimit (specialize F (u i)) ε σ) l (𝓝 (ordinaryLimit (specialize F 0) ε σ)) := by
  apply Filter.tendsto_of_seq_tendsto
  intro seq sl
  exact ordinary_limits_tendsto base (fun k => divs (seq k)) he unit cp dp tail (fun k => tails (seq k))
    (fun R _ => specialize_uniform_on_compact F σ (Icc 0 R) isCompact_Icc (ul.comp sl))

/-- The axis ordinate of the prescribed-height incoming graph. The singleton
level set is certified on the domain of the graph existence theorem. -/
def incomingHit (P : ℝ[X]) (ε σ h : ℝ) := sInf {b | ∃ y : ℝ → ℝ, IncomingGraph (fun x => P.eval (σ*x)) ε h y ∧ y 0=b}

theorem IncomingGraph.incomingHit_eq {P : ℝ[X]} {ε σ h : ℝ} {y : ℝ → ℝ} (he : 0≤ε)
    (G : IncomingGraph (fun x => P.eval (σ*x)) ε h y) : incomingHit P ε σ h=y 0 := by
  have s : {b | ∃ z : ℝ → ℝ, IncomingGraph (fun x => P.eval (σ*x)) ε h z ∧ z 0=b}={y 0} := by
    ext b
    constructor
    · rintro ⟨z,Z,rfl⟩
      exact Z.unique he (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn G (show 0∈Ici (0:ℝ) by simp)
    · rintro rfl; exact ⟨y,G,rfl⟩
  rw [incomingHit,s,csInf_singleton]

theorem IncomingGraph.unit_physical_mark {P : ℝ[X]} {σ h c d K : ℝ} {y : ℝ → ℝ}
    (G : IncomingGraph (fun x => P.eval (σ*x)) 1 h y) (unit : σ*σ=1) (cp : 0<c) (dp : 1<d)
    (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) : PhysicalIncomingMark P σ h (y 0) := by
  obtain ⟨T,tp,γ,_,curve,start,dec,_,escape,level⟩ := G.physical_ray unit zero_le_one cp dp tail
  exact ⟨T,tp,γ,curve,start,dec,escape,level⟩

/-- Both moving marks are realized by actual trajectories. The only old
ordinary datum needed is a positive launch; existence follows from the tail. -/
theorem polynomial_family_physical_limits (F : ℝ[X][X]) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ} (ul : Tendsto u l (𝓝 0)) {σ c d K h v : ℝ} (unit : σ*σ=1)
    (cp : 0<c) (dp : 2<d) (launch : 0<h) (base : X^2∣specialize F 0) (divs : ∀ i, X^2∣specialize F (u i))
    (tail : ∀ x≥K, c*x^d≤(specialize F 0).eval (σ*x))
    (tails : ∀ i, ∀ x≥K, c*x^d≤(specialize F (u i)).eval (σ*x)) :
    let P := specialize F 0
    let W := fun i => specialize F (u i)
    PhysicalIncomingMark P σ v (incomingHit P 1 σ v) ∧
    Tendsto (fun i => ordinaryLimit (W i) 1 σ) l (𝓝 (ordinaryLimit P 1 σ)) ∧
    Tendsto (fun i => lowerHit (field (W i) 1) σ h) l (𝓝 (lowerHit (field P 1) σ h)) ∧
    (∀ᶠ i in l, Nonempty (HalfFlight (field (W i) 1) σ h (lowerHit (field (W i) 1) σ h))) ∧
    (∀ i, PhysicalIncomingMark (W i) σ v (incomingHit (W i) 1 σ v)) ∧
    Tendsto (fun i => incomingHit (W i) 1 σ v) l (𝓝 (incomingHit P 1 σ v)) := by
  let G := polynomialIncomingFamily base zero_lt_one unit cp dp tail
  let G' := fun i => polynomialIncomingFamily (divs i) zero_lt_one unit cp dp (tails i)
  have ordinary := ordinary_return_limit base zero_lt_one unit cp dp.le tail
  obtain ⟨flight⟩ := ordinary.1 h launch
  have axis : (specialize F 0).eval 0=0 := by obtain ⟨D,eq⟩ := base; simp [eq]
  have sn : σ≠0 := fun eq => by simp [eq] at unit
  have real := continued_physical_hit F axis sn flight ul (tendsto_const_nhds (x := h))
  have inc := incoming_intercepts_tendstoUniformlyOn (H := v) G G' zero_le_one cp dp tail
    (Eventually.of_forall tails) (fun R _ => specialize_uniform_on_compact F σ (Icc 0 R) isCompact_Icc ul)
  dsimp only
  simp only [(G.solves v).incomingHit_eq zero_le_one,fun i => ((G' i).solves v).incomingHit_eq zero_le_one]
  exact ⟨(G.solves v).unit_physical_mark unit cp (by linarith) tail,
    polynomial_family_ordinary_limit F ul zero_lt_one unit cp dp base divs tail tails,
    real.1,real.2,
    fun i => ((G' i).solves v).unit_physical_mark unit cp (by linarith) (tails i),inc.tendsto_at (Set.self_mem_Iic (a := v))⟩

end SparseLienard
