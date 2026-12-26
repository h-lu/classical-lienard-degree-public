module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticFolds

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology

def prefixAction (P : ℝ[X]) (x : ℝ) := ∫ z in (0:ℝ)..x, (P.derivative.eval z)^2/z

theorem energy_continuous {P : ℝ[X]} (zero : P.derivative.eval 0=0) :
    Continuous (fun z : ℝ => (P.derivative.eval z)^2/z) := by
  obtain ⟨Q,eq⟩ := X_dvd_iff.mpr (P.derivative.coeff_zero_eq_eval_zero.trans zero)
  have factor : (fun z : ℝ => (P.derivative.eval z)^2/z) = fun z => z*(Q.eval z)^2 := by
    funext z
    rw [eq,eval_mul,eval_X]
    rcases eq_or_ne z 0 with rfl|nz
    · simp
    · field_simp
  rw [factor]; fun_prop

private theorem moment_add_left (P Q S : ℝ[X]) : moment (P+Q) S = moment P S+moment Q S := by
  simp only [moment,eval_add,add_mul]
  exact intervalIntegral.integral_add (P.continuous.mul S.derivative.continuous |>.intervalIntegrable ..)
    (Q.continuous.mul S.derivative.continuous |>.intervalIntegrable ..)

private theorem moment_scale_left (a : ℝ) (P Q : ℝ[X]) : moment (C a*P) Q=a*moment P Q := by
  simp only [moment,eval_mul,eval_C,mul_assoc,intervalIntegral.integral_const_mul]

private theorem moment_add_right (P Q S : ℝ[X]) : moment P (Q+S) = moment P Q+moment P S := by
  simp only [moment,derivative_add,eval_add,mul_add]
  exact intervalIntegral.integral_add (P.continuous.mul Q.derivative.continuous |>.intervalIntegrable ..)
    (P.continuous.mul S.derivative.continuous |>.intervalIntegrable ..)

private theorem moment_scale_right (a : ℝ) (P Q : ℝ[X]) : moment P (C a*Q)=a*moment P Q := by
  simp only [moment,derivative_C_mul,eval_mul,eval_C,mul_left_comm _ a,intervalIntegral.integral_const_mul]

theorem side_germ (s t : ℝ) : (sideProfile s t).eval 0=0 ∧ (sideProfile s t).derivative.eval 0=0 ∧
    (sideProfile s t).coeff 2=t^2 := by
  constructor
  · simp [sideProfile,E,oddPart,B,H]
  constructor
  · simp [sideProfile,E,oddPart,B,H,derivative_mul,derivative_pow]
  · have odd : oddPart t = C (5*t^2)*X^3 + C ((-23/2)*t^2+g*t^3)*X^5 +
        C ((13/2)*t^2-(65/49)*g*t^3)*X^7 := by
      apply Polynomial.funext; intro x; simp [oddPart,B,H]; ring
    simp only [sideProfile,odd,E,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]
    norm_num

/-- The physical prefix at the centre of the layer, including the exact
next-order remainder in t = sqrt(η). -/
theorem prefix_difference (t : ℝ) :
    prefixAction (sideProfile 1 t) 1-prefixAction (sideProfile (-1) t) 1 =
      -9*(493/2)*t^5+t^6*(4*g*moment Z H) := by
  let A := R^2+C (t^2)*D+C (t^3)*Z
  have diff : prefixAction (sideProfile 1 t) 1-prefixAction (sideProfile (-1) t) 1=4*moment A (oddPart t) := by
    rw [prefixAction,prefixAction,← intervalIntegral.integral_sub
      ((energy_continuous (side_germ 1 t).2.1).intervalIntegrable ..)
      ((energy_continuous (side_germ (-1) t).2.1).intervalIntegrable ..),moment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [sideProfile,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,one_mul,neg_one_mul,
      even_slope,A,eval_pow]
    rcases eq_or_ne z 0 with rfl|nz
    · simp [R,B,H,oddPart,derivative_mul,derivative_pow]
    · field_simp; ring
  rw [diff]
  simp only [A,oddPart,moment_add_left,moment_scale_left,moment_add_right,moment_scale_right]
  obtain ⟨a,b,c,d⟩ := balanced_moments
  rw [a,b,c]
  linear_combination t^5*d

theorem prefix_difference_limit :
    Tendsto (fun t : ℝ => (prefixAction (sideProfile 1 t) 1-prefixAction (sideProfile (-1) t) 1)/(9*t^5))
      (𝓝[>] 0) (𝓝 (-(493/2):ℝ)) := by
  have h : Tendsto (fun t : ℝ => -(493/2)+t*(4*g*moment Z H/9)) (𝓝 0) (𝓝 (-(493/2):ℝ)) := by
    simpa using (tendsto_const_nhds (x := (-(493/2):ℝ))).add ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const (4*g*moment Z H/9))
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0<t := ht
  rw [prefix_difference]; field_simp

/-- The normalized *actual* difference of two uncut prefixes, allowing
the entries on the two sides to move independently within the layer. -/
theorem moving_prefix_difference {u v : ℝ → ℝ} {a b : ℝ}
    (hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 a)) (hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun t : ℝ => (prefixAction (sideProfile 1 t) (1+t*u t)-prefixAction (sideProfile (-1) t) (1+t*v t))/(9*t^5))
      (𝓝[>] 0) (𝓝 (SplitCubic.action (-1) a-SplitCubic.action (-3) b-493/2)) := by
  have fromOne (s t w : ℝ) : (∫ z in (1:ℝ)..w, ((sideProfile s t).derivative.eval z)^2/z) =
      prefixAction (sideProfile s t) w-prefixAction (sideProfile s t) 1 := by
    have cont := energy_continuous (side_germ s t).2.1
    exact (intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)).symm
  have hp := local_action 1 (u:=fun _ => 0) tendsto_const_nhds hu
  have hm := local_action (-1) (u:=fun _ => 0) tendsto_const_nhds hv
  have sum := (hp.sub hm).add prefix_difference_limit
  simp only [mul_zero,add_zero,fromOne] at sum
  norm_num [SplitCubic.action] at sum ⊢
  apply sum.congr'
  filter_upwards with t
  ring

end ClassicalLienard.Octic

