module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Continuation

@[expose] public section

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped Topology ContDiff

/-- Two physical flights from the same launch agree up to the earlier hit. -/
theorem HalfFlight.agree {X σ h b c} (H : HalfFlight X σ h b) (K : HalfFlight X σ h c) :
    EqOn H.path K.path (Icc 0 (min H.time K.time)) := by
  let T := min H.time K.time
  have smooth : ContDiff ℝ 1 (fun z => σ • fieldValue X z) :=
    ((Hilbert16.polynomialJacobian X).1.const_smul σ).of_le (by simp)
  have within {d} (G : HalfFlight X σ h d) (le : T ≤ G.time) :
      IsIntegralCurveOn G.path (fun _ z => σ • fieldValue X z) (Icc 0 T) :=
    fun t ht => (G.solves t ⟨ht.1,ht.2.trans le⟩).mono (Icc_subset_Icc_right le)
  have dr := within H (min_le_left _ _)
  have dl := within K (min_le_right _ _)
  apply Hilbert16.continuousEndpointUniqueness univ _ isOpen_univ smooth.contDiffOn
    (Icc 0 T) ordConnected_Icc 0 ⟨le_rfl,le_min H.time_pos.le K.time_pos.le⟩ _ _
    dr.continuousOn dl.continuousOn (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  · intro t ht
    exact (dr t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  · intro t ht
    exact (dl t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  · exact H.start.trans K.start.symm

theorem HalfFlight.unique_hit {X σ h b c} (H : HalfFlight X σ h b) (K : HalfFlight X σ h c) :
    H.time = K.time ∧ b = c := by
  have earlier {b c} (F : HalfFlight X σ h b) (G : HalfFlight X σ h c) :
      ¬ F.time < G.time := by
    intro lt
    have e := F.agree G (show F.time ∈ Icc 0 (min F.time G.time) from
      ⟨F.time_pos.le,le_min le_rfl lt.le⟩)
    have side := G.side _ ⟨F.time_pos,lt⟩
    rw [← e,F.finish,axis_x,mul_zero] at side
    exact lt_irrefl _ side
  have tm := le_antisymm (le_of_not_gt (earlier K H)) (le_of_not_gt (earlier H K))
  have e := H.agree K (show H.time ∈ Icc 0 (min H.time K.time) by simp [tm,K.time_pos.le])
  rw [H.finish,tm,K.finish] at e
  exact ⟨tm,axis_injective e⟩

/-- The uniquely determined lower ordinate on the domain of actual flights. -/
def lowerHit (X : PolynomialVectorField) (σ h : ℝ) : ℝ :=
  open Classical in
  if ex : ∃ b, Nonempty (HalfFlight X σ h b) then ex.choose else 0

theorem lowerHit_eq {X σ h b} (H : HalfFlight X σ h b) : lowerHit X σ h = b := by
  classical
  have ex : ∃ c, Nonempty (HalfFlight X σ h c) := ⟨b,⟨H⟩⟩
  rw [lowerHit,dite_eq_left ex]
  exact (ex.choose_spec.some.unique_hit H).2

/-- On its physical domain this single-valued half-return is jointly C¹. -/
theorem smooth_lowerHit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (X : A → PolynomialVectorField)
    (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (X z.1) z.2))
    {p : A} {σ h b : ℝ} (H : HalfFlight (X p) σ h b) (hs : σ ≠ 0)
    (dep : fieldValue (X p) (axis h) 0 ≠ 0) (arr : fieldValue (X p) (axis b) 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : A × ℝ => lowerHit (X q.1) σ q.2) (p,h) := by
  obtain ⟨B,τ,_,_,sb,_,flights⟩ := continue_half X smooth H hs dep arr
  apply sb.congr_of_eventuallyEq
  filter_upwards [flights] with q hq
  obtain ⟨G,_⟩ := hq
  exact lowerHit_eq G

theorem continuous_lowerHit_parameter {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (X : A → PolynomialVectorField)
    (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (X z.1) z.2))
    {p : A} {σ h b : ℝ} (H : HalfFlight (X p) σ h b) (hs : σ ≠ 0)
    (dep : fieldValue (X p) (axis h) 0 ≠ 0) (arr : fieldValue (X p) (axis b) 0 ≠ 0) :
    ContinuousAt (fun a : A => lowerHit (X a) σ h) p := by
  have c := (smooth_lowerHit X smooth H hs dep arr).continuousAt
  exact c.comp (f := fun a : A => (a,h)) (x := p) (show ContinuousAt (fun a : A => (a,h)) p from
    (continuous_id.prodMk continuous_const).continuousAt)

/-- Opposite signs of actual continuous lower-hit differences enclose a
global periodic orbit whose unique positive-axis height is internal. -/
theorem orbit_in_bracket {P : Polynomial ℝ} {ε u v : ℝ} (hP : P.eval 0 = 0)
    (uv : u ≤ v) (flights : ∀ h ∈ Icc u v, ∀ σ ∈ ({(1:ℝ),-1} : Set ℝ),
      ∃ b, Nonempty (HalfFlight (field P ε) σ h b))
    (signs : let d := fun h => lowerHit (field P ε) 1 h - lowerHit (field P ε) (-1) h
      (d u < 0 ∧ 0 < d v) ∨ (0 < d u ∧ d v < 0)) :
    ∃ h ∈ Ioo u v, ∃ O, PeriodicOrbit (field P ε) O ∧ O ∩ upperAxis = {axis h} := by
  let X := field P ε
  have smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue X z.2) :=
    (Hilbert16.polynomialJacobian X).1.comp contDiff_snd
  have cont {σ : ℝ} (s : σ ∈ ({(1:ℝ),-1} : Set ℝ)) (nz : σ ≠ 0) :
      ContinuousOn (lowerHit X σ) (Icc u v) := by
    intro h hh
    obtain ⟨b,⟨H⟩⟩ := flights h hh σ s
    have dep : fieldValue X (axis h) 0 ≠ 0 := by simp [X,hP,H.upper_pos.ne']
    have arr : fieldValue X (axis b) 0 ≠ 0 := by simp [X,hP,H.lower_neg.ne]
    have c := smooth_lowerHit (fun _ : ℝ => X) smooth (p := 0) H nz dep arr
    exact c.continuousAt.comp_continuousWithinAt
      (continuous_const.prodMk continuous_id).continuousWithinAt
  let d := fun h => lowerHit X 1 h - lowerHit X (-1) h
  have dc : ContinuousOn d (Icc u v) := (cont (by simp) one_ne_zero).sub
    (cont (by simp) (neg_ne_zero.mpr one_ne_zero))
  change (d u < 0 ∧ 0 < d v) ∨ (0 < d u ∧ d v < 0) at signs
  have root : ∃ h ∈ Icc u v, d h = 0 := by
    rcases signs with ⟨l,r⟩ | ⟨l,r⟩
    · exact intermediate_value_Icc uv dc ⟨l.le,r.le⟩
    · exact intermediate_value_Icc' uv dc ⟨r.le,l.le⟩
  obtain ⟨h,hh,zero⟩ := root
  have hu : h ≠ u := fun e => by subst h; rcases signs with s|s <;> simp_all
  have hv : h ≠ v := fun e => by subst h; rcases signs with s|s <;> simp_all
  obtain ⟨a,⟨H⟩⟩ := flights h hh 1 (by simp)
  obtain ⟨b,⟨K⟩⟩ := flights h hh (-1) (by simp)
  change lowerHit X 1 h - lowerHit X (-1) h = 0 at zero
  have eq : a = b := (lowerHit_eq H).symm.trans ((sub_eq_zero.mp zero).trans (lowerHit_eq K))
  subst b
  exact ⟨h,⟨lt_of_le_of_ne hh.1 hu.symm,lt_of_le_of_ne hh.2 hv⟩,periodicOrbit_of_halves hP H K⟩

end SparseLienard
