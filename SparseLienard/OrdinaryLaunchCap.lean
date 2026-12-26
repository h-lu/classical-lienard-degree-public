module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryMinimum
public import SparseLienard.SuffixEnvelope

public section

/-! Reading the effective ordinary cap from a physical launch. The
estimates distinguish a regular rising crossing which remains below
all later values from a crossing followed by a deeper valley. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial

/-- The maximum attained before a physical turn differs from the actual
launch by at most sqrt(ε) times the turning radius. -/
theorem HalfFlight.prefix_max_at_launch {P : ℝ[X]} {ε σ h b t : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (tm : t∈Ioo 0 H.time)
    (turn : H.path t 1=P.eval (H.path t 0)) :
    let r := σ*H.path t 0
    let q := fun x => P.eval (σ*x)
    ∃ v∈Icc 0 r, (∀ x∈Icc 0 r, q x≤ q v) ∧ 0≤ h-q v ∧ h-q v≤ Real.sqrt ε*r := by
  obtain ⟨v,hv,largest,nn,sq⟩ := H.outward_suffix he unit zero tm turn (t := 0) (left_mem_Icc.mpr tm.1.le)
  simp only [H.start,axis_x,axis_y,mul_zero,zero_pow (by decide : 2≠0),sub_zero] at hv largest nn sq
  refine ⟨v,hv,largest,nn,(sq_le_sq₀ nn (mul_nonneg (Real.sqrt_nonneg _) (H.side t tm).le)).mp ?_⟩
  simpa only [mul_pow,Real.sq_sqrt he.le] using sq

/-- At an isolated rising crossing, later valleys that stay strictly
above the launch cannot change the effective cap. A prefix margin and
a crossing on the right locate the *actual* turn. -/
theorem HalfFlight.postTurnHeight_rising_crossing {P : ℝ[X]} {ε σ h b t a c R δ : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : t∈Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0))
    (rad : σ*H.path t 0≤ R) (room : Real.sqrt ε*R<δ) (ap : 0≤ a) (ac : a<c)
    (before : ∀ x∈Icc 0 a, P.eval (σ*x)≤ h-δ)
    (rise : MonotoneOn (fun x => P.eval (σ*x)) (Icc a c)) (after : ∀ x≥c, h<P.eval (σ*x)) :
    let r := σ*H.path t 0
    let q := fun x => P.eval (σ*x)
    r∈Ioo a c ∧ postTurnHeight q r=q r ∧ |postTurnHeight q r-h|≤ Real.sqrt ε*R := by
  let r := σ*H.path t 0
  let q := fun x => P.eval (σ*x)
  obtain ⟨v,hv,maxV,low,loss⟩ := H.prefix_max_at_launch he unit zero tm turn
  have leR := mul_le_mul_of_nonneg_left rad (Real.sqrt_nonneg ε)
  have va : a<v := by
    by_contra! le
    linarith only [before v ⟨hv.1,le⟩,room,loss,leR]
  have ar := va.trans_le hv.2
  have rc : r<c := by
    by_contra! le
    have hi := maxV c ⟨ap.trans ac.le,le⟩
    linarith only [hi,after c le_rfl,low]
  have same : q v=q r := le_antisymm (rise ⟨va.le,hv.2.trans rc.le⟩ ⟨ar.le,rc.le⟩ hv.2)
    (maxV r ⟨(H.side t tm).le,le_rfl⟩)
  have floor : IsLeast (q '' Ici r) (q r) := by
    refine ⟨⟨r,le_refl r,rfl⟩,?_⟩
    rintro _ ⟨x,rx,rfl⟩
    rcases le_total x c with middle|later
    · exact rise ⟨ar.le,rc.le⟩ ⟨ar.le.trans rx,middle⟩ rx
    · exact (show q r≤ h by change 0≤ h-q v at low; linarith only [low,same]).trans (after x later).le
  have cap : postTurnHeight q r=q r := floor.csInf_eq
  refine ⟨⟨ar,rc⟩,cap,?_⟩
  change |postTurnHeight q r-h|≤_
  rw [cap,← same,abs_sub_comm,abs_of_nonneg low]
  exact loss.trans leR

/-- At a launch preceding a lower valley, strict profile separation
identifies the effective cap with the minimum on the later interval.
This form also covers small perturbations with extra axis critical points. -/
theorem HalfFlight.postTurnHeight_later_valley {P : ℝ[X]} {ε σ h b t a c R δ v : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : t∈Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0))
    (rad : σ*H.path t 0≤ R) (room : Real.sqrt ε*R<δ) (ap : 0≤ a) (ac : a<c)
    (before : ∀ x∈Icc 0 a, P.eval (σ*x)≤ h-δ) (crest : h<P.eval (σ*c)) (cv : c≤ v)
    (floor : ∀ x≥a, P.eval (σ*v)≤ P.eval (σ*x)) :
    let r := σ*H.path t 0
    let q := fun x => P.eval (σ*x)
    r∈Ioo a c ∧ postTurnHeight q r=q v := by
  let r := σ*H.path t 0
  let q := fun x => P.eval (σ*x)
  obtain ⟨u,hu,maxU,low,loss⟩ := H.prefix_max_at_launch he unit zero tm turn
  have ar : a<r := by
    by_contra! le
    have early := before u ⟨hu.1,hu.2.trans le⟩
    linarith only [early,loss,mul_le_mul_of_nonneg_left rad (Real.sqrt_nonneg ε),room]
  have rc : r<c := by by_contra! le; linarith only [maxU c ⟨ap.trans ac.le,le⟩,low,crest]
  have least : IsLeast (q '' Ici r) (q v) :=
    ⟨⟨v,rc.le.trans cv,rfl⟩,by rintro _ ⟨x,rx,rfl⟩; exact floor x (ar.le.trans rx)⟩
  exact ⟨⟨ar,rc⟩,least.csInf_eq⟩

end SparseLienard
