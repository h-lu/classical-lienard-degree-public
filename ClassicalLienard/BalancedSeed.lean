module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticLists
public import ClassicalLienard.OcticGeometry

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter MeasureTheory Asymptotics
open scoped Topology

private theorem order_of_factor {f : ℝ → ℝ} (n : ℕ) (Q : ℝ[X]) (factor : ∀ x : ℝ, f x=x^n*Q.eval x) :
    f =O[𝓝 (0:ℝ)] (fun x => x^n) := by
  apply IsBigO.of_bound (‖Q.eval 0‖+1)
  filter_upwards [(Q.continuous.norm.tendsto 0).eventually_lt_const (by linarith : ‖Q.eval 0‖<‖Q.eval 0‖+1)] with x h
  rw [factor,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)

theorem original_germs (t : ℝ) :
    (∀ x, (E t).eval (-x)=(E t).eval x ∧ (oddPart t).eval (-x)= -(oddPart t).eval x) ∧
    (fun x : ℝ => (E t).eval x-t^2*x^2) =O[𝓝 (0:ℝ)] (fun x => x^4) ∧
    (fun x : ℝ => (oddPart t).eval x-5*t^2*x^3) =O[𝓝 (0:ℝ)] (fun x => x^5) := by
  refine ⟨fun x => ?_,?_,?_⟩
  · constructor <;> simp [E,oddPart,B,H] <;> ring
  · apply order_of_factor 4 (C (9/16:ℝ)-C (3/4:ℝ)*X^2+C (9/32:ℝ)*X^4+
      C (t^2)*(C (76/17:ℝ)-C (220/51:ℝ)*X^2)+C (t^3*(60166953/4624))*(C (1/4:ℝ)-C (1/6:ℝ)*X^2))
    intro x; simp [E]; ring
  · apply order_of_factor 5 (C ((-23/2)*t^2+g*t^3)+C ((13/2)*t^2-(65/49)*g*t^3)*X^2)
    intro x; simp [oddPart,B,H]; ring

/-- The integrand of (3.5), written on the whole positive ray. -/
def negativeDensity (t w z : ℝ) :=
  z*((w+(sideProfile 1 t).eval z)⁻¹-(w+(sideProfile (-1) t).eval z)⁻¹)

private theorem negative_integral {t : ℝ} (tp : 0<t) (small : t<1/15)
    (nonneg : ∀ s, s=1 ∨ s= -1 → ∀ z≥0, 0≤(sideProfile s t).eval z) :
    ∃ w>0, IntegrableOn (negativeDensity t w) (Ioi 0) ∧ (∫ z in Ioi (0:ℝ), negativeDensity t w z)<0 := by
  obtain ⟨w,wp,sign⟩ := ((eventually_gt_atTop (0:ℝ)).and (large_depth tp small)).exists
  obtain ⟨ed,ec,od,_⟩ := seed_degrees tp small
  let f := fun s z : ℝ => z/((sideProfile s t).eval z- -w)
  have integrable (s : ℝ) (side : s=1 ∨ s= -1) : IntegrableOn (f s) (Ioi 0) := by
    have low : (C s*oddPart t).natDegree < (E t).natDegree := (natDegree_C_mul_le ..).trans_lt (by omega)
    have deg : (sideProfile s t).natDegree=8 := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
    have top : 0<(sideProfile s t).leadingCoeff := by
      rw [sideProfile,leadingCoeff_add_of_degree_lt' (degree_lt_degree low),leadingCoeff,ed,ec]; norm_num
    exact radialMass_integrable_of_degree deg (by decide) top (neg_nonpos.mpr wp.le)
      (fun z zp => (neg_lt_zero.mpr wp).trans_le (nonneg s side z zp))
  have eq : negativeDensity t w=fun z => f 1 z-f (-1) z := by
    funext z
    simp only [negativeDensity,f,sub_neg_eq_add,add_comm w,div_eq_mul_inv,mul_sub]
  refine ⟨w,wp,?_⟩
  rw [eq]
  refine ⟨(integrable 1 (.inl rfl)).sub (integrable (-1) (.inr rfl)),?_⟩
  rw [integral_sub (integrable 1 (.inl rfl)) (integrable (-1) (.inr rfl))]
  apply sub_neg.mpr
  simpa [f,SparseLienard.radialMass,sideProfile,sub_eq_add_neg] using sign

structure BalancedSeed (η : ℝ) (P : SeedShoulder 1) (M : SeedShoulder (-1)) : Prop where
  parameter : 0<η
  parity : ∀ x, (E (√η)).eval (-x)=(E (√η)).eval x ∧ (oddPart (√η)).eval (-x)= -(oddPart (√η)).eval x
  evenGerm : (fun x : ℝ => (E (√η)).eval x-η*x^2) =O[𝓝 (0:ℝ)] (fun x => x^4)
  oddGerm : (fun x : ℝ => (oddPart (√η)).eval x-5*η*x^3) =O[𝓝 (0:ℝ)] (fun x => x^5)
  degrees : (E (√η)).natDegree=8 ∧ (E (√η)).coeff 8=9/32 ∧
    (oddPart (√η)).natDegree=7 ∧ 0<(oddPart (√η)).coeff 7
  positive : ∀ s, s=1 ∨ s= -1 → ∀ z>0, 0<(sideProfile s (√η)).eval z
  plusWell : SingleWell (sideProfile 1 (√η)) (P.landing (√η)) (P.peak (√η)) (P.minimum (√η))
  minusWell : SingleWell (sideProfile (-1) (√η)) (M.landing (√η)) (M.peak (√η)) (M.minimum (√η))
  sampleHeights : ∀ i, localHeight (√η) i=(E (√η)).eval 1+3*η^((3:ℝ)/2)*(SplitCubic.table i).y
  signs : SeedSignLists P M (√η)
  negative : ∃ w>0, IntegrableOn (negativeDensity (√η) w) (Ioi 0) ∧ (∫ z in Ioi (0:ℝ),negativeDensity (√η) w z)<0

/-- Lemma 4.1 in the parameter η of the frozen manuscript. The fold
and landing functions are chosen once for all sufficiently small η. -/
theorem balanced_octic_seed : ∃ (P : SeedShoulder 1) (M : SeedShoulder (-1)),
    ∀ᶠ η in 𝓝[>] (0:ℝ), BalancedSeed η P M := by
  obtain ⟨P⟩ := seed_shoulder (s:=1) (.inl rfl)
  obtain ⟨M⟩ := seed_shoulder (s:= -1) (.inr rfl)
  have root : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with η h
      exact Real.sqrt_pos.mpr h
  refine ⟨P,M,?_⟩
  filter_upwards [self_mem_nhdsWithin,root.eventually (simultaneous_seed_lists P M),
    root.eventually (P.geometry (.inl rfl)),root.eventually (M.geometry (.inr rfl)),
    root.eventually (positive_on_ray (s:=1) (.inl rfl)),root.eventually (positive_on_ray (s:= -1) (.inr rfl)),
    root.eventually ((eventually_lt_nhds (by norm_num : (0:ℝ)<1/15)).filter_mono nhdsWithin_le_nhds)]
    with η h signs p m pp pm small
  have pos : 0<η := h
  have tp := Real.sqrt_pos.mpr pos
  have g := original_germs (√η)
  rw [Real.sq_sqrt pos.le] at g
  have positive : ∀ s, s=1 ∨ s= -1 → ∀ z>0, 0<(sideProfile s (√η)).eval z := by
    rintro _ (rfl|rfl)
    · exact pp
    · exact pm
  refine ⟨pos,g.1,g.2.1,g.2.2,seed_degrees tp small,positive,p,m,?_,signs,negative_integral tp small ?_⟩
  · intro i
    rw [Real.rpow_div_two_eq_sqrt 3 pos.le,Real.rpow_ofNat]
    rfl
  · intro s side z zp
    rcases zp.eq_or_lt with rfl|zpos
    · rw [(side_germ s _).1]
    · exact (positive s side _ zpos).le

end ClassicalLienard.Octic

