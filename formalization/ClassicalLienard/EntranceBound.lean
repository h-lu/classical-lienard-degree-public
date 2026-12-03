import ClassicalLienard.CoreEntrance

noncomputable section
namespace ClassicalLienard
open Filter
open scoped Topology ENNReal

theorem entrance_degree_bound {n : ℕ} (hn : 11≤n) :
    OpenCycles n (12+7*((n-11)/2)) :=
  cycles_from_core_entrances _ (by omega)

/-- The asymptotic conclusion of Theorem 1.1, using physical compact and exterior entrance windows at every degree. -/
theorem classical_degree_liminf :
    (7/2 : ℝ≥0∞) ≤ liminf (fun n : ℕ => hyperbolicSup n/n) atTop := by
  have ratio : Tendsto (fun n : ℕ => (7/2 : ℝ)-30/n) atTop (𝓝 (7/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(7/2 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (30:ℝ)/n) atTop (𝓝 0))
  have lower : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((7/2 : ℝ)-30/n) ≤ hyperbolicSup n/n := by
    filter_upwards [eventually_ge_atTop 11] with n hn
    let k := 12+7*((n-11)/2)
    have arith : 7*n ≤ 2*k+60 := by dsimp [k]; omega
    have realArith : (7:ℝ)*n≤2*(k:ℝ)+60 := by exact_mod_cast arith
    have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    rw [show (7/2 : ℝ)-30/n=(((7:ℝ)*n-60)/2)/n by field_simp; ring,
      ENNReal.ofReal_div_of_pos np,ENNReal.ofReal_natCast]
    apply ENNReal.div_le_div_right
    have before := ENNReal.ofReal_le_ofReal (show ((7:ℝ)*n-60)/2≤(k:ℝ) by linarith)
    rw [ENNReal.ofReal_natCast] at before
    exact before.trans (entrance_degree_bound hn).le_hyperbolicSup
  have result := liminf_le_liminf lower
  rw [(ENNReal.tendsto_ofReal ratio).liminf_eq,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at result
  simpa using result

end ClassicalLienard
