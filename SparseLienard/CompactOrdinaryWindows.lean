module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.JoinedOrdinaryWindows
public import SparseLienard.OrdinaryCoefficientInterval

public section

/-! Alternating physical tests on a closed launch interval give isolated
marked cycles there and one nearby regular coefficient for every window. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 600000

theorem compact_ordinary_windows {P : ℝ[X]} {m n : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (h : Fin (n+1) → ℝ) (inc : StrictMono h)
    (domain : ∀ y∈Icc (h 0) (h (Fin.last n)), ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      ∃ b, Nonempty (HalfFlight (field P 1) σ y b))
    (marks : ∀ i, SignedOrdinaryHits P (h i) ((-1:ℝ)^i.val)) :
    OrdinaryWindowRealization P m (fun i : Fin n => h i.castSucc) (fun i => h i.succ) := by
  let X := field P 1
  let K := Icc (h 0) (h (Fin.last n))
  let g := fun y => lowerHit X 1 y-lowerHit X (-1) y
  have zero := ((double_zero_iff _).mp dvd).1
  have ab (i : Fin n) := inc (Fin.castSucc_lt_succ (i := i))
  have included (i : Fin n) {v} (hv : v∈Icc (h i.castSucc) (h i.succ)) : v∈K :=
    ⟨(inc.monotone (Fin.zero_le _)).trans hv.1,hv.2.trans (inc.monotone (Fin.le_last _))⟩
  have flights (i : Fin n) (v : ℝ) (hv : v∈Icc (h i.castSucc) (h i.succ)) (σ : ℝ) (hs : σ∈({(1:ℝ),-1}:Set ℝ)) :=
    domain v (included i hv) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using hs)
  have signed (i : Fin (n+1)) : 0<(-1:ℝ)^i.val*(-1*g (h i)) := by
    obtain ⟨l,r,⟨L⟩,⟨R⟩,sgn⟩ := marks i
    simpa only [g,X,lowerHit_eq L,lowerHit_eq R,neg_one_mul,neg_sub] using sgn
  have opposite := opposite_of_signed_alternation (fun i => g (h i)) 1 (by simpa only [one_mul,neg_one_mul] using signed)
  have analytic : AnalyticOnNhd ℝ g K := by
    intro y inside
    obtain ⟨_,⟨R⟩⟩ := domain y inside 1 (.inl rfl)
    obtain ⟨_,⟨L⟩⟩ := domain y inside (-1) (.inr rfl)
    exact (analytic_lowerHit zero one_ne_zero R).sub (analytic_lowerHit zero (by norm_num) L)
  have test : ∃ v∈K, lowerHit X 1 v≠lowerHit X (-1) v := by
    refine ⟨h 0,left_mem_Icc.mpr (inc.monotone (Fin.zero_le _)),?_⟩
    intro eq
    have pos := signed 0
    simp only [g,eq,sub_self,mul_zero,lt_self_iff_false] at pos
  have bracket (i : Fin n) := orbit_in_bracket (P := P) (ε := 1) zero (ab i).le (flights i) (opposite i)
  choose y inside O orbit sectionHit using bracket
  have order : StrictMono y := fun i j lt => ((inside i).2.trans_le (inc.monotone
    (show i.succ≤j.castSucc from lt))).trans (inside j).1
  refine ordinary_windows_of_brackets dvd hm odd _ _ (fun i => (ab i).le)
    (fun i j lt => inc.monotone (show i.succ≤j.castSucc from lt)) flights opposite ⟨O,?_,?_⟩
  · intro i j eq
    exact order.injective (axis_injective (singleton_injective
      ((sectionHit i).symm.trans ((congrArg (·∩upperAxis) eq).trans (sectionHit j)))))
  · intro i
    exact ⟨⟨orbit i,isolated_orbit_of_analytic_gap dvd zero_lt_one (orbit i) (sectionHit i)
      (included i ⟨(inside i).1.le,(inside i).2.le⟩) isPreconnected_Icc analytic test⟩,y i,inside i,sectionHit i⟩

end SparseLienard
