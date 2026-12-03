import ClassicalLienard.InductiveCycles

noncomputable section
namespace ClassicalLienard
open Filter
open scoped Topology ENNReal

theorem iterated_core_degree_bound {n : ℕ} (hn : 8≤n) :
    OpenCycles n (9+3*((n-8)/2)) :=
  cycles_from_iterated_core _ (by omega)

/-- Asymptotic contribution of the upper core windows, before adding
the entrance windows at the exterior crest. -/
theorem iterated_core_liminf :
    (3/2 : ℝ≥0∞) ≤ liminf (fun n : ℕ => hyperbolicSup n/n) atTop := by
  have ratio : Tendsto (fun n : ℕ => (3/2 : ℝ)-6/n) atTop (𝓝 (3/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(3/2 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (6:ℝ)/n) atTop (𝓝 0))
  have lower : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((3/2 : ℝ)-6/n) ≤ hyperbolicSup n/n := by
    filter_upwards [eventually_ge_atTop 8] with n hn
    let k := 9+3*((n-8)/2)
    have arith : 3*n ≤ 2*k+12 := by dsimp [k]; omega
    have realArith : (3:ℝ)*n≤2*(k:ℝ)+12 := by exact_mod_cast arith
    have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    rw [show (3/2 : ℝ)-6/n=(((3:ℝ)*n-12)/2)/n by field_simp; ring,
      ENNReal.ofReal_div_of_pos np,ENNReal.ofReal_natCast]
    apply ENNReal.div_le_div_right
    have before := ENNReal.ofReal_le_ofReal (show ((3:ℝ)*n-12)/2≤(k:ℝ) by linarith)
    rw [ENNReal.ofReal_natCast] at before
    exact before.trans (iterated_core_degree_bound hn).le_hyperbolicSup
  have result := liminf_le_liminf lower
  rw [(ENNReal.tendsto_ofReal ratio).liminf_eq,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at result
  simpa using result

end ClassicalLienard
