module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SupportedMatches
public import SparseLienard.RegularPhysicalMatches
public import SparseLienard.TailCoefficient
public import SparseLienard.PeriodicSection

public section

/-! Simultaneous regularization on finitely many signed windows.
Only flights on the compact launch windows of the original polynomial
are needed. Compactness supplies a common parameter neighborhood. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target MeasureTheory
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 500000

/-- Continue a whole compact set of actual flights in a smooth family
from the transverse axis sections of its reference polynomial. -/
theorem compact_flight_neighborhood {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (P : A → ℝ[X]) (ε : ℝ)
    (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) ε) z.2))
    (p : A) (zero : (P p).eval 0=0) {K : Set ℝ} (compact : IsCompact K) {σ : ℝ} (nz : σ≠0)
    (flights : ∀ h∈K, ∃ b, Nonempty (HalfFlight (field (P p) ε) σ h b)) :
    ∀ᶠ q in 𝓝 p, ∀ h∈K, ∃ b, Nonempty (HalfFlight (field (P q) ε) σ h b) := by
  let D := {z : A × ℝ | ∃ b, Nonempty (HalfFlight (field (P z.1) ε) σ z.2 b)}
  have near (h : ℝ) (hh : h∈K) : D∈𝓝 p ×ˢ 𝓝 h := by
    rw [← nhds_prod_eq]
    obtain ⟨b,⟨H⟩⟩ := flights h hh
    obtain ⟨_,_,_,_,_,_,localFlights⟩ := continue_half (fun q => field (P q) ε) smooth H nz
      (by simp [zero,H.upper_pos.ne']) (by simp [zero,H.lower_neg.ne])
    filter_upwards [localFlights] with z hz
    obtain ⟨G,_⟩ := hz
    exact ⟨_,⟨G⟩⟩
  obtain ⟨U,inU,V,inV,sub⟩ := Filter.mem_prod_iff.mp (compact.mem_prod_nhdsSet_of_forall near)
  filter_upwards [inU] with q hq
  exact fun h hh => sub (show (q,h)∈U ×ˢ V from ⟨hq,subset_of_mem_nhdsSet inV hh⟩)

/-- An arbitrarily small change to a single odd coefficient gives a
simple actual match in each prescribed window, with exact support.
The endpoint orientations may vary from window to window. -/
theorem regular_matches_in_windows {P : ℝ[X]} {m n : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (lo hi : Fin n → ℝ) (span : ∀ i, lo i≤hi i)
    (flights : ∀ i h, h∈Icc (lo i) (hi i) → ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ h b))
    (signs : let d := fun y => lowerHit (field P 1) 1 y-lowerHit (field P 1) (-1) y
      ∀ i, (d (lo i)<0 ∧ 0<d (hi i)) ∨ (0<d (lo i) ∧ d (hi i)<0))
    {U : Set ℝ} (near : U∈𝓝 0) :
    ∃ a∈U, let F := P+C a*X^m
      F.support=insert m P.support ∧ ∃ y b : Fin n → ℝ, ∀ i, y i∈Ioo (lo i) (hi i) ∧
        Nonempty (HalfFlight (field F 1) 1 (y i) (b i)) ∧ Nonempty (HalfFlight (field F 1) (-1) (y i) (b i)) ∧
        deriv (lowerHit (field F 1) 1) (y i)≠deriv (lowerHit (field F 1) (-1)) (y i) := by
  let Q : ℝ[X] := X^m
  let F := fun a : ℝ => P+C a*Q
  let Xf := fun a : ℝ => field (F a) 1
  let d := fun a h => lowerHit (Xf a) 1 h-lowerHit (Xf a) (-1) h
  have pz := ((double_zero_iff P).mp dvd).1
  have qz : Q.eval 0=0 := by simp [Q,show m≠0 by omega]
  have initial : F 0=P := by simp [F]
  have zero (a : ℝ) : (F a).eval 0=0 := by simp [F,pz,qz]
  have each (i : Fin n) : ∀ᶠ a in 𝓝 (0:ℝ),
      (∀ y∈Icc (lo i) (hi i), ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (Xf a) σ y b)) ∧
      ((d a (lo i)<0 ∧ 0<d a (hi i)) ∨ (0<d a (lo i) ∧ d a (hi i)<0)) := by
    have nearSide (σ : ℝ) (side : σ∈({(1:ℝ),-1}:Set ℝ)) (nz : σ≠0) :=
      compact_flight_neighborhood F 1 (affine_field_smooth P Q 1) 0 (zero 0) (isCompact_Icc (a := lo i) (b := hi i)) nz
        (fun h hh => by rw [initial]; exact flights i h hh σ side)
    have cont (y : ℝ) (hy : y∈Icc (lo i) (hi i)) : ContinuousAt (fun a => d a y) 0 := by
      have c (σ : ℝ) (side : σ∈({(1:ℝ),-1}:Set ℝ)) (nz : σ≠0) : ContinuousAt (fun a => lowerHit (Xf a) σ y) 0 := by
        obtain ⟨b,⟨H⟩⟩ := flights i y hy σ side
        have G : HalfFlight (Xf 0) σ y b := by simpa only [Xf,initial] using H
        exact continuous_lowerHit_parameter Xf (affine_field_smooth P Q 1) G nz (by simp [Xf,zero,G.upper_pos.ne'])
          (by simp [Xf,zero,G.lower_neg.ne])
      exact (c 1 (by simp) one_ne_zero).sub (c (-1) (by simp) (by norm_num))
    have lc := cont _ (left_mem_Icc.mpr (span i))
    have hc := cont _ (right_mem_Icc.mpr (span i))
    have s : (d 0 (lo i)<0 ∧ 0<d 0 (hi i)) ∨ (0<d 0 (lo i) ∧ d 0 (hi i)<0) := by
      simpa only [d,Xf,initial] using signs i
    have stable : ∀ᶠ a in 𝓝 (0:ℝ), (d a (lo i)<0 ∧ 0<d a (hi i)) ∨ (0<d a (lo i) ∧ d a (hi i)<0) := by
      rcases s with ⟨l,h⟩|⟨l,h⟩
      · exact ((lc.eventually_lt continuousAt_const l).and (continuousAt_const.eventually_lt hc h)).mono fun _ => Or.inl
      · exact ((continuousAt_const.eventually_lt lc l).and (hc.eventually_lt continuousAt_const h)).mono fun _ => Or.inr
    filter_upwards [nearSide 1 (by simp) one_ne_zero,nearSide (-1) (by simp) (by norm_num),stable] with a right left good
    refine ⟨fun y hy σ side => ?_,good⟩
    rcases side with eq|eq
    · simpa only [eq] using right y hy
    · change σ= -1 at eq; simpa only [eq] using left y hy
  have reg := ae_simple_physical_matches (ε := 1) zero_lt_one pz qz (odd_monomial_rotates odd)
  obtain ⟨V,sub,op,base⟩ := mem_nhds_iff.mp (Filter.inter_mem near (eventually_all.mpr each))
  obtain ⟨a,mem,regular,avoid⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (op.measure_pos volume ⟨0,base⟩).ne'
    (ae_restrict_of_ae (reg.and (volume.ae_ne (-P.coeff m))))
  obtain ⟨inside,windows⟩ := sub mem
  have found (i : Fin n) : ∃ y∈Ioo (lo i) (hi i), ∃ b,
      Nonempty (HalfFlight (Xf a) 1 y b) ∧ Nonempty (HalfFlight (Xf a) (-1) y b) := by
    obtain ⟨v,loc,O,orbit,mark⟩ := orbit_in_bracket (zero a) (span i) (windows i).1 (windows i).2
    obtain ⟨y,b,r,l,axisMark⟩ := matched_halves_of_periodic_orbit (add_monomial_double_zero dvd hm a) zero_lt_one orbit
    have eq := axis_injective (singleton_injective (axisMark.symm.trans mark))
    exact ⟨y,eq ▸ loc,b,r,l⟩
  choose y loc b right left using found
  exact ⟨a,inside,support_add_rotation avoid,y,b,fun i => ⟨loc i,right i,left i,regular _ _ (right i).some (left i).some⟩⟩

/-- A finite set of ordered signed windows in the original physical
field gives a nonempty open set with that many simultaneous hyperbolic
limit cycles and exactly the indicated support. -/
theorem openRealization_of_signed_windows {P : ℝ[X]} {m n : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (lo hi : Fin n → ℝ) (span : ∀ i, lo i≤hi i) (ordered : ∀ i j, i<j → hi i≤lo j)
    (flights : ∀ i h, h∈Icc (lo i) (hi i) → ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ h b))
    (signs : let d := fun y => lowerHit (field P 1) 1 y-lowerHit (field P 1) (-1) y
      ∀ i, (d (lo i)<0 ∧ 0<d (hi i)) ∨ (0<d (lo i) ∧ d (hi i)<0)) :
    openRealization (insert m P.support) n := by
  obtain ⟨a,_,supp,y,b,tests⟩ := regular_matches_in_windows dvd hm odd lo hi span flights signs (U := univ) Filter.univ_mem
  have inc : StrictMono y := fun i j ij => ((tests i).1.2.trans_le (ordered i j ij)).trans (tests j).1.1
  have z := ((double_zero_iff P).mp dvd).1
  have ne : (0:ℕ)≠m := by omega
  exact openRealization_of_matches_on_support supp (by simp [ne,mem_support_iff,coeff_zero_eq_eval_zero,z]) y b inc.injective
    (fun i => (tests i).2.1.some) (fun i => (tests i).2.2.1.some) (fun i => (tests i).2.2.2)

end SparseLienard
