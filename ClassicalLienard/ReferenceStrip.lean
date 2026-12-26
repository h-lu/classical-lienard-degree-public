module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreBarrier
public import ClassicalLienard.Secant
public import SparseLienard.LowerBarrier
import all ClassicalLienard.Secant

public section

noncomputable section
namespace ClassicalLienard
open Set Filter SparseLienard Polynomial Hilbert16Target
open scoped Topology
open private potential_deriv from ClassicalLienard.Secant

theorem ordinate_continuous {q : ℝ → ℝ} {ε h b : ℝ} (G : PotentialGraph q ε h b) :
    ContinuousOn (ordinateRadius G) (Icc b h) :=
  G.continuous.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hy => ⟨sub_nonneg.mpr hy.2,sub_le_sub_left hy.1 _⟩)

theorem ordinate_nonneg {q : ℝ → ℝ} {ε h b y : ℝ} (G : PotentialGraph q ε h b) (hy : y∈Icc b h) :
    0≤ordinateRadius G y := G.radius_nonneg ⟨sub_nonneg.mpr hy.2,sub_le_sub_left hy.1 _⟩

theorem physical_radius_bound {P : ℝ[X]} {σ h b A B : ℝ} (unit : σ*σ=1) (H : HalfFlight (field P 1) σ h b)
    (bound : ∀ t∈Icc 0 H.time, A*(H.path t 0)^2≤H.path t 1+B) :
    ∃ G : PotentialGraph (fun r => P.eval (σ*r)) 1 h b, ∀ y∈Icc b h, A*(ordinateRadius G y)^2≤y+B := by
  obtain ⟨G,g⟩ := H.potential zero_lt_one unit
  refine ⟨G,?_⟩
  intro y hy
  have yc : ContinuousOn (fun t => H.path t 1) (Icc 0 H.time) :=
    (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' H.time_pos.le yc (show y∈Icc (H.path H.time 1) (H.path 0 1) by
    simpa only [H.start,H.finish,axis_y] using hy)
  rw [← eq,ordinateRadius,g t ht,mul_pow,show σ^2=1 by simpa [pow_two] using unit,one_mul]
  exact bound t ht

/-- On every ordinate between 1 and 2 an upper launch which has already
descended one more unit stays a fixed radial distance from zero. -/
theorem potential_lower_strip {q : ℝ → ℝ} {h b δ : ℝ} (G : PotentialGraph q 1 h b)
    (high : 3<h) (low : b<1) (δp : 0<δ) (small : δ≤1/2)
    (floor : ∀ r≥0, r^2/2≤δ → q r≤1/2) :
    ∀ y∈Icc (1:ℝ) 2, δ≤ordinatePotential G y := by
  intro y hy
  let z := fun t : ℝ => y+1-t
  let v := fun t => ordinatePotential G (z t)
  have span (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : z t∈Ioo b h := by
    dsimp only [z]; constructor <;> linarith only [low,high,ht.1,ht.2,hy.1,hy.2]
  have cont : ContinuousOn v (Icc 0 1) :=
    ((((ordinate_continuous G).pow 2).div_const 2).comp
      (continuousOn_const.sub continuousOn_id) (fun t ht => Ioo_subset_Icc_self (span t ht)))
  let f := fun t => v t-δ*t
  let d := fun t => z t-q (ordinateRadius G (z t))-δ
  have deriv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt f (d t) t := by
    convert! ((potential_deriv G (span t (Ioo_subset_Icc_self ht))).comp t
      ((hasDerivAt_id t).const_sub (y+1))).sub ((hasDerivAt_id t).const_mul δ) using 1
    dsimp only [d]; ring
  have result := nonneg_of_deriv_on_negative zero_le_one (cont.sub (continuousOn_const.mul continuousOn_id))
    (show 0≤f 0 by simp only [f,v,ordinatePotential,mul_zero,sub_zero]; positivity) deriv (by
      intro t ht neg
      have rpos := ordinate_nonneg G (Ioo_subset_Icc_self (span t (Ioo_subset_Icc_self ht)))
      have rb : (ordinateRadius G (z t))^2/2≤δ := by
        change v t≤δ
        have below : v t<δ*t := sub_neg.mp neg
        exact below.le.trans (mul_le_of_le_one_right δp.le ht.2.le)
      have qf := floor _ rpos rb
      change 0≤z t-q (ordinateRadius G (z t))-δ
      have yp : 1≤z t := by dsimp [z]; linarith only [hy.1,ht.2]
      linarith only [qf,small,yp])
  simpa [f,v,z] using result

/-- If the two lower-axis hits are ordered the wrong way, the signed
potential gap on their common band must grow exponentially. The input
bounds are one-sided and remain meaningful at zero radius. -/
theorem forced_growth {d v : ℝ → ℝ} {l Y c : ℝ} (lo : l≤1) (room : 2≤Y)
    (dc : ContinuousOn d (Icc l Y)) (de : ∀ y∈Ioo l Y, HasDerivAt d (v y) y) (start : 0≤d l)
    (negative : ∀ y∈Ioo l Y, d y<0 → 3*d y≤v y)
    (positive : ∀ y∈Ioo l Y, 0≤d y → d y≤v y)
    (kick : ∀ y∈Ioo (1:ℝ) 2, 0≤d y → c≤v y) : c*Real.exp (Y-2)≤d Y := by
  have nonnegative (y : ℝ) (hy : y∈Icc l Y) : 0≤d y := by
    let f := fun t => d (l+t)*Real.exp (-3*(l+t))
    let rate := fun t => (v (l+t)-3*d (l+t))*Real.exp (-3*(l+t))
    have loc {t : ℝ} (ht : t∈Icc 0 (y-l)) : l+t∈Icc l Y := by
      constructor <;> linarith only [hy.2,ht.1,ht.2]
    have inner {t : ℝ} (ht : t∈Ioo 0 (y-l)) : l+t∈Ioo l Y := by
      constructor <;> linarith only [hy.2,ht.1,ht.2]
    have cont : ContinuousOn f (Icc 0 (y-l)) := (dc.comp (continuousOn_const.add continuousOn_id) (fun _ h => loc h)).mul (by fun_prop)
    have diff (t : ℝ) (ht : t∈Ioo 0 (y-l)) : HasDerivAt f (rate t) t := by
      have lin := (hasDerivAt_id t).const_add l
      convert! ((de _ (inner ht)).comp t lin).mul ((lin.const_mul (-3)).exp) using 1
      dsimp only [rate,Function.comp_apply,id_eq]; ring
    have h := nonneg_of_deriv_on_negative (sub_nonneg.mpr hy.1) cont
      (show 0≤f 0 by simpa [f] using mul_nonneg start (Real.exp_pos (-3*l)).le) diff (by
        intro t ht hn
        have dn : d (l+t)<0 := neg_of_mul_neg_left hn (Real.exp_pos _).le
        exact mul_nonneg (sub_nonneg.mpr (negative _ (inner ht) dn)) (Real.exp_pos _).le)
    have value := nonneg_of_mul_nonneg_left h (Real.exp_pos _)
    simpa [f] using value
  have m1 : Icc (1:ℝ) 2⊆Icc l Y := Icc_subset_Icc lo room
  have m2 : Icc (2:ℝ) Y⊆Icc l Y := Icc_subset_Icc_left (by linarith)
  have one : c≤d 2-d 1 := by
    have inc := interval_increment_nonneg (by norm_num : (1:ℝ)≤2)
      ((dc.mono m1).sub (continuousOn_const.mul continuousOn_id)) (f':=fun y => v y-c)
      (fun y hy => by
        convert! (de y ⟨lo.trans_lt hy.1,hy.2.trans_le room⟩).sub ((hasDerivAt_id y).const_mul c) using 1
        ring)
      (fun y hy => sub_nonneg.mpr (kick y hy (nonnegative y (m1 (Ioo_subset_Icc_self hy)))))
    dsimp at inc; linarith only [inc]
  have mono : MonotoneOn (fun y => d y*Real.exp (-y)) (Icc 2 Y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) ((dc.mono m2).mul (by fun_prop))
      (f':=fun y => (v y-d y)*Real.exp (-y))
    · intro y hy; rw [interior_Icc] at hy
      have deriv := (de y ⟨lt_of_le_of_lt (by linarith only [lo] : l≤2) hy.1,hy.2⟩).mul (hasDerivAt_id y).neg.exp
      convert! deriv.hasDerivWithinAt using 1
      simp only [Pi.neg_apply,id_eq]
      ring
    · intro y hy; rw [interior_Icc] at hy
      have hy' : y∈Ioo l Y := ⟨lt_of_le_of_lt (by linarith only [lo] : l≤2) hy.1,hy.2⟩
      exact mul_nonneg (sub_nonneg.mpr (positive y hy' (nonnegative _ (Ioo_subset_Icc_self hy')))) (Real.exp_pos _).le
  have order := mono (left_mem_Icc.mpr room) (right_mem_Icc.mpr room) room
  rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg]
  have startPos := nonnegative 1 (m1 (by norm_num))
  have finish := mul_le_mul_of_nonneg_right order (Real.exp_pos Y).le
  change d 2*Real.exp (-2)*Real.exp Y≤d Y*Real.exp (-Y)*Real.exp Y at finish
  rw [mul_assoc (d Y),← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at finish
  calc _ ≤ d 2 * Real.exp (-2) * Real.exp Y := by
         rw [mul_comm (Real.exp Y),← mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [one,startPos]) (Real.exp_pos _).le) (Real.exp_pos _).le
       _ ≤ _ := finish

end ClassicalLienard

