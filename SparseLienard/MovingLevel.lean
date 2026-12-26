module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ParametricLevel

@[expose] public section

/-! Local continuation of a regular polynomial level and a simple
critical point under two independent perturbation coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem perturbedProfile_smooth (E Q R : ℝ[X]) :
    ContDiff ℝ 1 (fun w : (ℝ × ℝ) × ℝ => perturbedProfile E Q R w.1 w.2) := by
  have smooth (P : ℝ[X]) : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P 1
  exact ((smooth E |>.comp contDiff_snd).add ((contDiff_fst.comp contDiff_fst).mul
    ((smooth Q).comp contDiff_snd))).add ((contDiff_snd.comp contDiff_fst).mul ((smooth R).comp contDiff_snd))

structure MovingLevel (E Q R : ℝ[X]) (h : ℝ × ℝ → ℝ) (radius : ℝ) where
  point : ℝ × ℝ → ℝ
  initial : point 0=radius
  smooth : ContDiffAt ℝ 1 point 0
  hits : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), perturbedProfile E Q R z (point z)=h z
  unique : ∀ᶠ w in 𝓝 ((0:ℝ × ℝ),radius), perturbedProfile E Q R w.1 w.2=h w.1 ↔ point w.1=w.2

/-- A local inverse at a regular moving level, with local uniqueness.
The height can itself be the critical value of a continued floor. -/
theorem moving_level_exists (E Q R : ℝ[X]) {h : ℝ × ℝ → ℝ} {r : ℝ}
    (hc : ContDiffAt ℝ 1 h 0) (hit : E.eval r=h 0) (nz : E.derivative.eval r≠0) :
    Nonempty (MovingLevel E Q R h r) := by
  let u := ((0:ℝ × ℝ),r)
  let f := fun w : (ℝ × ℝ) × ℝ => perturbedProfile E Q R w.1 w.2-h w.1
  have sm : ContDiffAt ℝ 1 f u := (perturbedProfile_smooth E Q R).contDiffAt.sub (hc.comp u contDiffAt_fst)
  have zero : f u=0 := by simp [f,u,perturbedProfile,hit]
  have slice : HasDerivAt (fun x => f (0,x)) (E.derivative.eval r) r := by
    simpa [f,perturbedProfile] using (E.hasDerivAt r).sub_const (h 0)
  obtain ⟨G,start,smooth,hits,uniq⟩ := regular_scalar_level sm zero slice nz
  exact ⟨⟨G,start,smooth,hits.mono (fun _ v => sub_eq_zero.mp v),
    uniq.mono (fun _ eq => sub_eq_zero.symm.trans eq)⟩⟩

/-- A simple critical point is continued by solving the derivative
equation. Its critical value and all level inverses vary jointly in
both perturbation coefficients. -/
theorem moving_floor_and_landing (E Q R : ℝ[X]) {c a : ℝ}
    (critical : E.derivative.eval c=0) (simple : E.derivative.derivative.eval c≠0)
    (landing : E.eval a=E.eval c) (regular : E.derivative.eval a≠0) :
    ∃ C : MovingLevel E.derivative Q.derivative R.derivative (fun _ => 0) c,
      Nonempty (MovingLevel E Q R (fun z => perturbedProfile E Q R z (C.point z)) a) := by
  obtain ⟨C⟩ := moving_level_exists E.derivative Q.derivative R.derivative contDiffAt_const critical simple
  have sm := (perturbedProfile_smooth E Q R).contDiffAt.comp (0:ℝ × ℝ) (contDiffAt_id.prodMk C.smooth)
  refine ⟨C,moving_level_exists E Q R sm ?_ regular⟩
  simp [C.initial,perturbedProfile,landing]

theorem MovingLevel.along {E Q R : ℝ[X]} {h : ℝ × ℝ → ℝ} {r : ℝ}
    (G : MovingLevel E Q R h r) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    let z := fun t : ℝ => (t,s t)
    DifferentiableAt ℝ (fun t => G.point (z t)) 0 ∧
      (fun t => perturbedProfile E Q R (z t) (G.point (z t))) =ᶠ[𝓝 0] (fun t => h (z t)) := by
  let z := fun t : ℝ => (t,s t)
  have zd : DifferentiableAt ℝ z 0 := differentiableAt_id.prodMk sd.differentiableAt
  have base : z 0=0 := Prod.ext rfl sz
  have gd : DifferentiableAt ℝ G.point (z 0) := base ▸ G.smooth.differentiableAt one_ne_zero
  exact ⟨gd.comp 0 zd,(base ▸ zd.continuousAt.tendsto).eventually G.hits⟩

end SparseLienard
