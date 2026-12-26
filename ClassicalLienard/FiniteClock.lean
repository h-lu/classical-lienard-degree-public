module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreTiltLoss
public import SparseLienard.InwardClock

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology

/-- Split the true inward time at d. On the outer piece, loss of ordinate
pays at least εd per time unit. The last piece uses its exact radial clock. -/
theorem inward_clock_split {P : ℝ[X]} {ε σ h b τ d : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : τ∈Ioo 0 F.time) (turn : F.path τ 1=P.eval (F.path τ 0))
    (dp : 0<d) (coverage : 2*d<σ*F.path τ 0) :
    ∃ y, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 (2*d)) y ∧ y 0=b ∧
      ε*(F.time-τ)≤(h-b)/d+(∫ x in (0:ℝ)..d, ε/(P.eval (σ*x)-y x)) := by
  let r := fun t => σ*F.path t 0
  let q := fun x => P.eval (σ*x)
  let J := Icc τ F.time
  have tx (t : ℝ) : σ*r t=F.path t 0 := by simp [r,← mul_assoc,unit]
  have rc : ContinuousOn r J := continuousOn_const.mul ((continuous_apply 0).comp_continuousOn
    (F.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le)))
  have stop : r F.time=0 := by simp [r,F.finish]
  obtain ⟨t,_,_,sign⟩ := F.unique_turn zero ep
  obtain rfl := ((sign τ ⟨tm.1.le,tm.2.le⟩).2.2).mp (sub_eq_zero.mpr turn)
  have down : AntitoneOn r J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) rc (f':=fun s => F.path s 1-P.eval (F.path s 0))
    · intro s hs
      rw [interior_Icc] at hs
      exact (F.radial_velocity unit ⟨tm.1.trans hs.1,hs.2⟩).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (((sign s ⟨tm.1.le.trans hs.1.le,hs.2.le⟩).2.1).mpr hs.1).le
  have before : d<r τ := by dsimp [r]; linarith only [coverage,dp]
  obtain ⟨s,hs,atS⟩ := intermediate_value_Icc' tm.2.le rc
    (show d∈Icc (r F.time) (r τ) from ⟨stop ▸ dp.le,before.le⟩)
  change r s=d at atS
  obtain ⟨y,G,hit,onLeg⟩ := F.inward_graph ep unit zero tm turn coverage
  refine ⟨y,G,hit,?_⟩
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have on (z : ℝ) (hz : z∈Icc s F.time) : r z∈Icc 0 d := by
    have sub : z∈J := ⟨hs.1.trans hz.1,hz.2⟩
    exact ⟨stop ▸ down sub (right_mem_Icc.mpr tm.2.le) hz.2,atS ▸ down hs sub hz.1⟩
  let f := fun x => ε/(q x-y x)
  have sub : Icc 0 d ⊆ Icc 0 (2*d) := Icc_subset_Icc_right (by linarith)
  have fc : ContinuousOn f (Icc 0 d) := continuousOn_const.div (qc.continuousOn.sub (G.continuous.mono sub))
    (fun x hx => (sub_pos.mpr (G.below x (sub hx))).ne')
  obtain ⟨U,uc,jet⟩ := interval_primitive dp.le fc
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le dp.le uc.continuousOn
    (fun x hx => jet x ⟨hx.1.le,hx.2.le⟩) (fc.intervalIntegrable_of_Icc dp.le)
  have dc (z : ℝ) (hz : z∈Ioo s F.time) : HasDerivAt (fun v => U (r v)) (-ε) z := by
    have iz := on z (Ioo_subset_Icc_self hz)
    have loc : z∈J := ⟨hs.1.trans hz.1.le,hz.2.le⟩
    have eq := onLeg z loc (sub iz).2
    change y (r z)=F.path z 1 at eq
    convert! (jet _ iz).comp z (F.radial_velocity unit ⟨tm.1.trans_le (hs.1.trans hz.1.le),hz.2⟩) using 1
    dsimp only [f,q]
    rw [tx,← eq]
    have nz := (sub_pos.mpr (G.below _ (sub iz))).ne'
    change P.eval (σ*r z)-y (r z)≠0 at nz
    rw [tx] at nz
    field_simp
    ring
  have elapsed := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    (f:=fun v => U (r v)) (uc.comp_continuousOn (rc.mono (Icc_subset_Icc_left hs.1))) dc
    (continuous_const.intervalIntegrable ..)
  rw [intervalIntegral.integral_const,smul_eq_mul,stop,atS] at elapsed
  have ycont := (continuous_apply 1).comp_continuousOn (F.solves.continuousOn.mono
    (Icc_subset_Icc tm.1.le hs.2 : Icc τ s ⊆ Icc 0 F.time))
  have yd (z : ℝ) (hz : z∈Ioo τ s) : HasDerivAt (fun v => F.path v 1) (-ε*r z) z := by
    have inT : z∈Ioo 0 F.time := ⟨tm.1.trans hz.1,hz.2.trans_le hs.2⟩
    have de := hasDerivAt_pi.mp ((F.solves z (Ioo_subset_Icc_self inT)).hasDerivAt (Icc_mem_nhds inT.1 inT.2)) 1
    convert! de using 1; simp [r]; ring
  have dec : AntitoneOn (fun z => F.path z 1+(ε*d)*z) (Icc τ s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (ycont.add (continuous_const.mul continuous_id).continuousOn)
      (f':=fun z => -ε*r z+ε*d)
    · intro z hz
      rw [interior_Icc] at hz
      convert! ((yd z hz).add ((hasDerivAt_id z).const_mul (ε*d))).hasDerivWithinAt using 1
      ring
    · intro z hz
      rw [interior_Icc] at hz
      have lo := down ⟨hz.1.le,hz.2.le.trans hs.2⟩ hs hz.2.le
      rw [atS] at lo
      linarith only [mul_le_mul_of_nonneg_left lo ep.le]
  have spent := dec (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  have ord := (F.ordinate_strictAnti ep).antitoneOn
  have launch := ord (left_mem_Icc.mpr F.time_pos.le) (Ioo_subset_Icc_self tm) tm.1.le
  have finish := ord ⟨tm.1.le.trans hs.1,hs.2⟩ (right_mem_Icc.mpr F.time_pos.le) hs.2
  change F.path τ 1≤F.path 0 1 at launch
  rw [F.start] at launch
  change F.path F.time 1≤F.path s 1 at finish
  rw [F.finish] at finish
  change F.path τ 1≤h at launch
  change b≤F.path s 1 at finish
  have outer : ε*(s-τ)≤(h-b)/d := by
    apply (le_div_iff₀ dp).mpr
    linarith only [spent,launch,finish]
  change ε*(F.time-τ)≤(h-b)/d+(∫ x in (0:ℝ)..d, f x)
  linarith only [outer,int,elapsed]

end ClassicalLienard

