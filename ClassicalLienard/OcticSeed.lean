module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticRetained
public import ClassicalLienard.TailMass

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology
attribute [local irreducible] sideProfile prefixAction

def seedHeight (t ξ : ℝ) := (E t).eval 1+3*t^3*ξ
def foldScale (s : ℝ) := Real.sqrt ((2-s)/3)

structure SeedShoulder (s : ℝ) where
  peak : ℝ → ℝ
  minimum : ℝ → ℝ
  landing : ℝ → ℝ
  peakRate : Tendsto (fun t => ((sideProfile s t).eval (peak t)-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ))
    (𝓝 (SplitCubic.upperFold (-8*s) (foldScale s)))
  minimumRate : Tendsto (fun t => ((sideProfile s t).eval (minimum t)-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ))
    (𝓝 (SplitCubic.lowerFold (-8*s) (foldScale s)))
  landingRate : Tendsto (fun t => (landing t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-2*foldScale s))
  deletionRate : Tendsto (fun t => deletion (sideProfile s t) (landing t) (minimum t)/(9*t^5)) (𝓝[>] (0:ℝ))
    (𝓝 (SplitCubic.action (-2+s) (foldScale s)-SplitCubic.action (-2+s) (-2*foldScale s)))
  rawPeak : Tendsto (fun t => (sideProfile s t).eval (peak t)) (𝓝[>] (0:ℝ)) (𝓝 (3/32 : ℝ))
  rawMinimum : Tendsto (fun t => (sideProfile s t).eval (minimum t)) (𝓝[>] (0:ℝ)) (𝓝 (3/32 : ℝ))
  curvature : ∀ᶠ t in 𝓝[>] (0:ℝ), (sideProfile s t).derivative.derivative.eval (peak t)<0 ∧
    0<(sideProfile s t).derivative.derivative.eval (minimum t)
  valid : ∀ᶠ t in 𝓝[>] (0:ℝ),
    0<landing t ∧ landing t<peak t ∧ peak t < minimum t ∧
    0<(sideProfile s t).derivative.eval (landing t) ∧ (sideProfile s t).eval (landing t)=(sideProfile s t).eval (minimum t) ∧
    (∀ z>0, (sideProfile s t).derivative.eval z=0 ↔ z=peak t ∨ z=minimum t) ∧
    ∀ z∈Ioo 0 (peak t), (sideProfile s t).eval z=(sideProfile s t).eval (minimum t) → z=landing t

theorem seed_shoulder {s : ℝ} (side : s=1 ∨ s= -1) : Nonempty (SeedShoulder s) := by
  obtain ⟨p,q,r,rc,dc,valid⟩ := landing_with_action side
  obtain ⟨p',q',_,_,pv,qv,_,_,up,dn,shape⟩ := all_folds side
  have same : ∀ᶠ t in 𝓝[>] (0:ℝ), p t=p' t ∧ q t=q' t := by
    filter_upwards [valid,shape] with t one two
    have pp := one.1.trans one.2.1
    have qp := pp.trans one.2.2.1
    have ref := two.2.2.2.2
    have ori := one.2.2.2.2.2.1
    rcases (ref (p t) pp).mp ((ori _ pp).mpr (.inl rfl)) with a|a <;>
      rcases (ref (q t) qp).mp ((ori _ qp).mpr (.inr rfl)) with b|b
    · linarith only [a,b,one.2.2.1]
    · exact ⟨a,b⟩
    · linarith only [a,b,one.2.2.1,two.2.1]
    · linarith only [a,b,one.2.2.1]
  refine ⟨⟨p,q,r,up.congr' ?_,dn.congr' ?_,rc,dc,
    (pv.mono_left nhdsWithin_le_nhds).congr' ?_,(qv.mono_left nhdsWithin_le_nhds).congr' ?_,?_,valid⟩⟩
  · filter_upwards [same] with t h; rw [h.1]
  · filter_upwards [same] with t h; rw [h.2]
  · filter_upwards [same] with t h; rw [h.1]
  · filter_upwards [same] with t h; rw [h.2]
  · filter_upwards [same,shape] with t h g
    rw [h.1,h.2]; exact ⟨g.2.2.1,g.2.2.2.1⟩

def SeedShoulder.incomingAction {s : ℝ} (S : SeedShoulder s) (t Y : ℝ) :=
  prefixAction (sideProfile s t) (largestEntry (sideProfile s t) Y)-
    if (sideProfile s t).eval (S.minimum t)<Y then deletion (sideProfile s t) (S.landing t) (S.minimum t) else 0

def SeedShoulder.upperAction {s : ℝ} (S : SeedShoulder s) (t Y : ℝ) :=
  if (sideProfile s t).eval (S.minimum t)<Y ∧ Y<(sideProfile s t).eval (S.peak t)
  then prefixAction (sideProfile s t) (S.landing t) else S.incomingAction t Y

theorem height_limit (ξ : ℝ) : Tendsto (fun t => seedHeight t ξ) (𝓝 0) (𝓝 (3/32 : ℝ)) := by
  have cont : Continuous (fun t => seedHeight t ξ) := by simp [seedHeight,E]; fun_prop
  have at0 : seedHeight 0 ξ=3/32 := by norm_num [seedHeight,E]
  simpa only [at0] using cont.tendsto 0

theorem eventual_below {f : ℝ → ℝ} {ξ h : ℝ}
    (lim : Tendsto (fun t => (f t-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ)) (𝓝 h)) (lt : ξ<h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), seedHeight t ξ < f t := by
  filter_upwards [lim.eventually_const_lt lt,self_mem_nhdsWithin] with t q ht
  have pos : 0<t := ht
  have cmp := (lt_div_iff₀ (show 0<3*t^3 by positivity)).mp q
  unfold seedHeight; linarith

theorem eventual_above {f : ℝ → ℝ} {ξ h : ℝ}
    (lim : Tendsto (fun t => (f t-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ)) (𝓝 h)) (lt : h<ξ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < seedHeight t ξ := by
  filter_upwards [lim.eventually_lt_const lt,self_mem_nhdsWithin] with t q ht
  have pos : 0<t := ht
  have cmp := (div_lt_iff₀ (show 0<3*t^3 by positivity)).mp q
  unfold seedHeight; linarith

private theorem growing {s t : ℝ} (tp : 0<t) (small : t<1/15) : Tendsto (sideProfile s t).eval atTop atTop := by
  obtain ⟨ed,ec,od,_⟩ := seed_degrees tp small
  have low : (C s*oddPart t).natDegree < (E t).natDegree := (natDegree_C_mul_le ..).trans_lt (by omega)
  have degree : 0<(sideProfile s t).degree := natDegree_pos_iff_degree_pos.mp (by
    rw [sideProfile,natDegree_add_eq_left_of_natDegree_lt low,ed]; decide)
  have lc : 0≤(sideProfile s t).leadingCoeff := by
    rw [sideProfile,leadingCoeff_add_of_degree_lt' (degree_lt_degree low),leadingCoeff,ed,ec]; norm_num
  exact (sideProfile s t).tendsto_atTop_of_leadingCoeff_nonneg degree lc

private theorem increment_limit {u : ℝ → ℝ} {x : ℝ} (s : ℝ) (hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 x)) :
    Tendsto (fun t => (prefixAction (sideProfile s t) (1+t*u t)-prefixAction (sideProfile s t) 1)/(9*t^5))
      (𝓝[>] (0:ℝ)) (𝓝 (SplitCubic.action (-2+s) x)) := by
  have h := local_action s (u:=fun _ => (0:ℝ)) tendsto_const_nhds hu
  simp only [mul_zero,add_zero,show SplitCubic.action (-2+s) 0=0 by simp [SplitCubic.action],sub_zero] at h
  apply h.congr'
  filter_upwards with t
  have cont := energy_continuous (side_germ s t).2.1
  rw [prefixAction,prefixAction,intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)]

private theorem outside_entry {s ξ : ℝ} (side : s=1 ∨ s= -1) (S : SeedShoulder s)
    (outside : ξ<SplitCubic.lowerFold (-8*s) (foldScale s) ∨ SplitCubic.upperFold (-8*s) (foldScale s)<ξ) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (SplitCubic.largest (-2+s) (-8*s) ξ)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), largestEntry (sideProfile s t) (seedHeight t ξ)=1+t*u t := by
  let k := foldScale s
  have dp : 0<(2-s)/3 := by rcases side with rfl|rfl <;> norm_num
  have kp : 0<k := Real.sqrt_pos.mpr dp
  have sq : k^2=(2-s)/3 := Real.sq_sqrt dp.le
  obtain ⟨root,reg⟩ := SplitCubic.root_outside_window kp (by linarith only [sq] : -2+s= -3*k^2) outside
  obtain ⟨u,uc,entry⟩ := local_entry root (by linarith only [reg])
  have u1 : Tendsto (fun t : ℝ => 1+t*u t) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_id.mul uc)
  have sep : SplitCubic.lowerFold (-8*s) k<SplitCubic.upperFold (-8*s) k := by
    unfold SplitCubic.lowerFold SplitCubic.upperFold; linarith [pow_pos kp 3]
  have limits : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (seedHeight t ξ<(sideProfile s t).eval (S.minimum t) ∧ seedHeight t ξ<(sideProfile s t).eval (S.peak t)) ∨
      ((sideProfile s t).eval (S.minimum t)<seedHeight t ξ ∧ (sideProfile s t).eval (S.peak t)<seedHeight t ξ) := by
    rcases outside with low|high
    · exact ((eventual_below S.minimumRate low).and (eventual_below S.peakRate (low.trans sep))).mono fun _ h => Or.inl h
    · exact ((eventual_above S.minimumRate (sep.trans high)).and (eventual_above S.peakRate high)).mono fun _ h => Or.inr h
  refine ⟨u,uc.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [S.valid,entry,limits,(u1.eventually_const_lt zero_lt_one).filter_mono nhdsWithin_le_nhds,
    ((height_limit ξ).eventually_const_lt (by norm_num : (0:ℝ)<3/32)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/15)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t Svalid roots branch up hp small tp
  apply largestEntry_eq up roots.1
  intro z zp hit
  have shape := Svalid.2.2.2.2.2.1
  rcases branch with below|above
  · apply unique_level_below (growing (s:=s) tp small) _ zp up hit roots.1
    intro x xp xx
    rcases (shape x xp).mp xx with eq|eq
    · exact eq ▸ below.2
    · exact eq ▸ below.1
  · apply unique_level_above _ _ zp up hit roots.1
    · rw [(side_germ s t).1]; exact hp
    · intro x xp xx
      rcases (shape x xp).mp xx with eq|eq
      · exact eq ▸ above.2
      · exact eq ▸ above.1

/-- The upper retained action at every regular height of the cubic chart,
including heights strictly inside the open fold window. -/
theorem SeedShoulder.upper_limit {s ξ : ℝ} (S : SeedShoulder s) (side : s=1 ∨ s= -1)
    (lo : ξ≠SplitCubic.lowerFold (-8*s) (foldScale s)) (hi : ξ≠SplitCubic.upperFold (-8*s) (foldScale s)) :
    Tendsto (fun t => (S.upperAction t (seedHeight t ξ)-prefixAction (sideProfile s t) 1)/(9*t^5))
      (𝓝[>] (0:ℝ)) (𝓝 (SplitCubic.upper (-2+s) (-8*s) (foldScale s) ξ)) := by
  rcases lt_or_gt_of_ne lo with below|after
  · obtain ⟨u,uc,eq⟩ := outside_entry side S (.inl below)
    have start := increment_limit s uc
    simp only [SplitCubic.upper,SplitCubic.incoming,below.not_gt,false_and,ite_false,sub_zero]
    apply start.congr'
    filter_upwards [eventual_below S.minimumRate below,eq] with t low root
    simp only [SeedShoulder.upperAction,SeedShoulder.incomingAction,low.not_gt,false_and,ite_false,sub_zero,root]
  · rcases lt_or_gt_of_ne hi with middle|above
    · have land := increment_limit s S.landingRate
      simp only [SplitCubic.upper,after,middle,and_self,ite_true]
      apply land.congr'
      filter_upwards [eventual_above S.minimumRate after,eventual_below S.peakRate middle,self_mem_nhdsWithin] with t l h tp
      have pos : 0<t := tp
      simp only [SeedShoulder.upperAction,l,h,and_self,ite_true]
      rw [show 1+t*((S.landing t-1)/t)=S.landing t by field_simp; ring]
    · obtain ⟨u,uc,eq⟩ := outside_entry side S (.inr above)
      have start := (increment_limit s uc).sub S.deletionRate
      simp only [SplitCubic.upper,SplitCubic.incoming,after,above.not_gt,and_false,ite_false,ite_true]
      apply start.congr'
      filter_upwards [eventual_above S.minimumRate after,eventual_above S.peakRate above,eq] with t l h root
      simp only [SeedShoulder.upperAction,SeedShoulder.incomingAction,l,h.not_gt,and_false,ite_false,ite_true,root]
      ring

end ClassicalLienard.Octic

