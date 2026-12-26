module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Field
public import SmoothFirstReturn
public import Paper.Analysis.FiniteIntervalGluing

@[expose] public section

/-! Physical right-forward and left-backward flights. Time runs from the
upper axis to the lower axis in both stored halves. -/

noncomputable section

namespace SparseLienard

open Set Hilbert16Target PlanarDynamics
open scoped Topology ContDiff

structure HalfFlight (X : PolynomialVectorField) (σ h b : ℝ) where
  time : ℝ
  path : ℝ → Plane
  time_pos : 0 < time
  upper_pos : 0 < h
  lower_neg : b < 0
  start : path 0 = axis h
  finish : path time = axis b
  solves : IsIntegralCurveOn path (fun _ z => σ • fieldValue X z) (Icc 0 time)
  side : ∀ t ∈ Ioo 0 time, 0 < σ * path t 0

/-- Given matched lower endpoints, traverse the right leg and then traverse
the left leg in reverse. The seam lies on the negative axis. -/
theorem join_halves {X h k b} (r : HalfFlight X 1 h b) (l : HalfFlight X (-1) k b) :
    ∃ γ : ℝ → Plane,
      IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 (r.time + l.time)) ∧
      γ 0 = axis h ∧ γ (r.time + l.time) = axis k ∧
      IsFirstReturn γ upperAxis (r.time + l.time) ∧
      EqOn γ r.path (Icc 0 r.time) ∧
      EqOn γ (fun t => l.path ((r.time + l.time) - t)) (Icc r.time (r.time + l.time)) := by
  let T := r.time + l.time
  have shift (t : ℝ) (ht : t ∈ Icc r.time T) : T - t ∈ Icc 0 l.time :=
    ⟨sub_nonneg.mpr ht.2, by dsimp [T]; linarith [ht.1]⟩
  have reverse : IsIntegralCurveOn (fun t => l.path (T - t)) (fun _ => fieldValue X)
      (Icc r.time T) := by
    intro t ht
    simpa [Function.comp_def] using (l.solves _ (shift t ht)).scomp t
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt shift
  have right : IsIntegralCurveOn r.path (fun _ => fieldValue X) (Icc 0 r.time) := by
    simpa using r.solves
  have seam : r.path r.time = l.path (T - r.time) := by simp [T, r.finish, l.finish]
  obtain ⟨γ, ode, er, el⟩ := Hilbert16.finiteIntervalGluing (fun _ => fieldValue X)
    0 r.time T r.time_pos.le (le_add_of_nonneg_right l.time_pos.le)
    r.path (fun t => l.path (T - t)) right reverse seam
  have beginAt := (er ⟨le_rfl, r.time_pos.le⟩).trans r.start
  have endAt : γ T = axis k := by
    rw [el ⟨le_add_of_nonneg_right l.time_pos.le, le_rfl⟩]
    simp [T, l.start]
  refine ⟨γ, ode, beginAt, endAt, ⟨add_pos r.time_pos l.time_pos,
    beginAt ▸ axis_mem_upper.mpr r.upper_pos, endAt ▸ axis_mem_upper.mpr l.upper_pos, ?_⟩,
    er, el⟩
  intro t ht
  rcases lt_trichotomy t r.time with before | atSeam | after
  · rw [er ⟨ht.1.le, before.le⟩]
    intro hz
    exact (show 0 < r.path t 0 by simpa using r.side t ⟨ht.1, before⟩).ne' hz.1
  · subst t
    rw [er ⟨r.time_pos.le, le_rfl⟩, r.finish, axis_mem_upper]
    exact not_lt.mpr r.lower_neg.le
  · rw [el ⟨after.le, ht.2.le⟩]
    have inside : T - t ∈ Ioo 0 l.time := ⟨sub_pos.mpr ht.2, by dsimp [T]; linarith⟩
    have hs := l.side _ inside
    intro hz
    change l.path (T - t) 0 = 0 ∧ _ at hz
    simp [hz.1] at hs

/-- A closed, regular finite integral curve of a polynomial field gives a
global periodic solution with precisely the one-flight image. -/
theorem periodicSolution_of_closedFlight {X : PolynomialVectorField} {T : ℝ} {γ : ℝ → Plane}
    (hT : 0 < T) (solves : IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 T))
    (closes : γ T = γ 0) (regular : fieldValue X (γ 0) ≠ 0) :
    ∃ β, PeriodicSolution X β T ∧ EqOn β γ (Icc 0 T) ∧ range β = γ '' Icc 0 T := by
  have interiorODE (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt γ (fieldValue X (γ t)) t :=
    (solves t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨e,W,Φ,he,_,hd,_,smooth,_,_,ode,agree,_⟩ :=
    Hilbert16.smoothODEDependence univ (fun (_ : ℝ) (_ : ℝ) => fieldValue X) isOpen_univ
      (((Hilbert16.polynomialJacobian X).1.comp contDiff_snd.snd).contDiffOn)
      0 T 0 0 γ hT.le ⟨le_rfl, hT.le⟩ (fun t ht => (solves t ht).continuousWithinAt)
      interiorODE (fun _ _ => mem_univ _)
  let d := ((0 : ℝ), (0 : ℝ), γ 0)
  let J := Ioo (0 - e) (T + e)
  have cc : Icc 0 T ⊆ J := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have reg : ContDiffOn ℝ ∞ (Φ d) J :=
    smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨hd, ht⟩)
  have eqs : EqOn (Φ d) γ (Icc 0 T) := fun t ht => agree t ht
  have e₀ := eqs ⟨le_rfl, hT.le⟩
  obtain ⟨β,_,_,agreeβ,hp,hi,_⟩ := Hilbert16.closedOrbitExtension X T hT J isOpen_Ioo
    ordConnected_Ioo cc (Φ d) reg (ode d hd)
    ((eqs ⟨hT.le, le_rfl⟩).trans (closes.trans e₀.symm)) (e₀ ▸ regular)
  exact ⟨β, hp, agreeβ.trans eqs, hi.trans (image_congr eqs)⟩

theorem periodicOrbit_of_closedFlight {X : PolynomialVectorField} {T : ℝ} {γ : ℝ → Plane}
    (hT : 0 < T) (solves : IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 T))
    (closes : γ T = γ 0) (regular : fieldValue X (γ 0) ≠ 0) :
    PeriodicOrbit X (γ '' Icc 0 T) := by
  obtain ⟨β,hβ,_,im⟩ := periodicSolution_of_closedFlight hT solves closes regular
  exact ⟨β,T,hβ,im⟩

/-- Equality of the actual lower hits produces a physical periodic orbit
that meets the positive axis at exactly its stated launch. -/
theorem periodicOrbit_of_halves {P ε h b} (hP : Polynomial.eval 0 P = 0)
    (r : HalfFlight (field P ε) 1 h b) (l : HalfFlight (field P ε) (-1) h b) :
    ∃ O, PeriodicOrbit (field P ε) O ∧ O ∩ upperAxis = {axis h} := by
  obtain ⟨γ,ode,start,finish,first,_,_⟩ := join_halves r l
  have regular : fieldValue (field P ε) (γ 0) ≠ 0 := by
    intro e
    have := congrFun e 0
    simp [start, hP, r.upper_pos.ne'] at this
  have closed := finish.trans start.symm
  refine ⟨_, periodicOrbit_of_closedFlight first.positive ode closed regular, ?_⟩
  ext z
  constructor
  · rintro ⟨im, sec⟩
    exact (first.eq_start_of_mem_image closed sec im).trans start
  · rintro rfl
    exact ⟨start ▸ mem_image_of_mem γ ⟨le_rfl, first.positive.le⟩,
      axis_mem_upper.mpr r.upper_pos⟩

end SparseLienard
