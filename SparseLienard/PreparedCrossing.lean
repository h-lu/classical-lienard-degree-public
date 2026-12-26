module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryCrossing
public import SparseLienard.FirstCrossingWindow
public import SparseLienard.FixedCutAction
public import SparseLienard.PreparedOrdinaryRate

public section

/-! Uniform physical ordinary error at a regular launch. Both
orientations and every bounded seed coefficient use the same fixed
crossing window and exterior cut. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- Prepared coefficients approach the origin uniformly for both reflected
sides and for all seed coefficients in a bounded interval. -/
theorem eventually_prepared_parameters {m : ℕ} (hm : 1 ≤ m) (b B : ℝ)
    {prop : ℝ × ℝ → Prop} (good : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), prop z) :
    ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam|≤B → ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      prop (σ*(b/S),σ*(lam/S^m)) := by
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp good
  have van (v : ℝ) : Tendsto (fun S : ℝ => v/S) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul v
  filter_upwards [(van |b|).eventually_lt_const dp,(van B).eventually_lt_const dp,eventually_ge_atTop (1:ℝ)]
    with S small seed one
  intro lam hb σ side
  have sp := zero_lt_one.trans_le one
  have sm : 0<S^m := pow_pos sp _
  have powers : S≤S^m := by simpa using pow_le_pow_right₀ one hm
  have a : |b/S|<δ := by simpa only [abs_div,abs_of_pos sp] using small
  have u : |lam/S^m|<δ := by
    rw [abs_div,abs_of_pos sm]
    exact (div_le_div₀ ((abs_nonneg lam).trans hb) hb sp powers).trans_lt seed
  apply ball
  change max (dist (σ*(b/S)) 0) (dist (σ*(lam/S^m)) 0)<δ
  rcases side with rfl|rfl <;> simpa only [Real.dist_0_eq_abs,one_mul,neg_one_mul,abs_neg,max_lt_iff] using And.intro a u

/-- The ordinary cost on the prepared field can be integrated up to a
fixed point after the first crossing. Its integrand still takes the
minimum through the full exterior cutoff. -/
theorem prepared_ordinary_prefix_rate {E Q g k w : ℝ[X]} {m : ℕ} {h b B A : ℝ}
    (W : FirstCrossingWindow E h) (hp : 0<h) (hm : 2 ≤ m) (odd : Odd m)
    (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree) (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree)
    (e2 : X^2∣E) (q2 : X^2∣Q) (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x)
    (gd : ∀ x, x*g.eval x=E.derivative.eval x) (kd : ∀ x, x*k.eval x=Q.derivative.eval x)
    (wd : ∀ x, x*w.eval x=(X^m : ℝ[X]).derivative.eval x)
    (cut : AboveHeightCut E Q (X^m) h A) (dA : W.right≤A) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam|≤B → ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      let V := S^(2*m)
      let P := preparedPolynomial E Q m S b lam
      let z := (σ*(b/S),σ*(lam/S^m))
      ∃ y : ℝ, Nonempty (HalfFlight (field P 1) σ (V*h) y) ∧ ordinaryLimit P 1 σ<y ∧
        |-(S/V)^2*Real.log ((y-ordinaryLimit P 1 σ)/V)-inwardWeightedAction
          (profileCap E Q (X^m) z h A) (perturbedPolynomial g k w z) W.right|≤C/S^2 := by
  let R : ℝ[X] := X^m
  have dr : R.natDegree<E.natDegree := by simpa [R] using md
  have r2 : X^2∣R := pow_dvd_pow X hm
  have rr (x : ℝ) : R.eval (-x)= -R.eval x := by simp [R,odd.neg_pow]
  obtain ⟨C,cp,rates⟩ := prepared_positive_ordinary_rate (b := b) (B := B) hp.le hm odd lp dp dq md e2 q2 ee oq gd kd wd
  obtain ⟨δ,δp,stable⟩ := W.stable Q R
  have small : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1|<1 ∧ |z.2|<1 :=
    (continuous_fst.continuousAt.abs.eventually_lt continuousAt_const (by norm_num)).and
      (continuous_snd.continuousAt.abs.eventually_lt continuousAt_const (by norm_num))
  obtain ⟨K,_,tails⟩ := perturbed_rising_tail lp dp dq dr
  let d := W.right
  have dpos : 0<d := W.left_nonneg.trans_lt W.lt_right
  let D := 2*familyBound g k w d+d*familyBound g.derivative k.derivative w.derivative d
  have dn : 0≤D := by dsimp only [D]; positivity [familyBound_nonneg g k w d,familyBound_nonneg g.derivative k.derivative w.derivative d]
  refine ⟨C+d*D,add_pos_of_pos_of_nonneg cp (mul_nonneg dpos.le dn),?_⟩
  filter_upwards [rates,eventually_prepared_parameters (by omega : 1 ≤ m) b B (small.and stable),
    eventually_ge_atTop (1:ℝ),eventually_gt_atTop (d/δ)] with S real shape one far
  intro lam bound σ side
  let V := S^(2*m)
  let p := perturbedPolynomial E Q R (b/S,lam/S^m)
  let z := (σ*(b/S),σ*(lam/S^m))
  let q := perturbedProfile E Q R z
  let G := perturbedPolynomial g k w z
  let P := preparedPolynomial E Q m S b lam
  let start := turnPotential P 1 σ (V*h)/S^2
  let I := turnInwardAction q G
  obtain ⟨y,physical,above,u,startU,_,value,err⟩ := real lam bound σ side h ⟨hp,le_rfl⟩
  obtain ⟨⟨one1,one2⟩,before,edge,rise⟩ := shape lam bound σ side
  have z1 : |z.1|≤1 := one1.le
  have z2 : |z.2|≤1 := one2.le
  obtain ⟨sideQ,_,_,p2⟩ := perturbed_side_data (b/S,lam/S^m) σ side e2 q2 r2 ee oq rr gd kd wd
  change (fun x => p.eval (σ*x))=q at sideQ
  have sp := zero_lt_one.trans_le one
  have vp : 0<V := pow_pos sp _
  have ratio := preparation_ratio_bounds hm one
  have ep : 0<(S/V)^2 := sq_pos_of_pos ratio.1
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have p0 : p.eval 0=0 := by obtain ⟨U,e⟩ := p2; change p=_ at e; rw [e]; simp
  have grow : Tendsto q atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop K).mono
    fun x hx => (tails x hx z z1 z2).1) ((tendsto_rpow_atTop (show (0:ℝ)<E.natDegree by exact_mod_cast (show 0<E.natDegree by omega))).const_mul_atTop (div_pos lp (by norm_num : (0:ℝ)<4)))
  have qb : h<p.eval (σ*d) := (congrFun sideQ d).symm ▸ edge
  obtain ⟨_,⟨F⟩⟩ := halfFlight_of_radius_barrier p2 ep unit hp dpos qb
  obtain ⟨t,tm,turn,_⟩ := F.unique_turn p0 ep
  have hits := sub_eq_zero.mp turn
  have room : Real.sqrt ((S/V)^2)*d<δ := by
    rw [Real.sqrt_sq ratio.1.le]
    have ds := (div_lt_iff₀ δp).mp far
    have cut' : (1/S)*d<δ := by field_simp; linarith only [ds]
    exact (mul_le_mul_of_nonneg_right ratio.2.2 dpos.le).trans_lt cut'
  have prof := F.postTurnHeight_fixed_cut ep unit p0 tm hits W.left_nonneg W.lt_right room
    (fun x hx => (congrFun sideQ x).symm ▸ before x hx) qb (sideQ ▸ rise) (sideQ ▸ grow)
  change _ ∧ |postTurnHeight (fun x => p.eval (σ*x)) (σ*F.path t 0)-cappedTailMinimum (fun x => p.eval (σ*x)) h d|≤_ at prof
  rw [sideQ,Real.sqrt_sq ratio.1.le] at prof
  have turnScale := F.turnPotential_rescale ep p0 sp vp
  have restore : (S/V)^2*(V/S)^2=1 := by field_simp
  rw [prepared_as_rescaled hm sp b lam,restore] at turnScale
  have rad : Real.sqrt (2*start)=σ*F.path t 0 := by
    dsimp only [start,P]
    rw [turnScale,mul_div_cancel_left₀ _ (pow_ne_zero 2 sp.ne'),F.turnPotential_eq ep p0 tm hits]
    have sq : 2*(F.path t 0^2/2)=(σ*F.path t 0)^2 := by rw [mul_pow,sq σ,unit,one_mul]; ring
    rw [sq,Real.sqrt_sq (F.side t tm).le]
  have eq : I u=cappedInwardAction q G (postTurnHeight q (σ*F.path t 0)) d := by
    have loc : Real.sqrt (2*start)≤d := rad ▸ prof.1.2.le
    rw [← rad]
    exact value d loc
  have smooth : ContDiff ℝ 1 q := by
    rw [show q=(perturbedPolynomial E Q R z).eval from (funext (perturbedPolynomial_eval E Q R z)).symm]
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (perturbedPolynomial E Q R z) 1
  have cap := cappedInwardAction_height_lipschitz G smooth dpos.le (postTurnHeight q (σ*F.path t 0)) (cappedTailMinimum q h d)
  rw [abs_sub_comm (cappedTailMinimum q h d)] at cap
  have size := perturbed_slope_variation g k w z1 z2 dpos.le
  have perturb : |I u-inwardWeightedAction (profileCap E Q R z h A) G d|≤(S/V)*d*D := by
    change |I u-inwardWeightedAction (fun x => min h (suffixMin q A x)) G d|≤_
    rw [eq,← capped_action_prefix smooth.continuous G dpos.le dA h (fun x hx => (cut.2 z z1 z2 x hx).le)]
    exact cap.trans (mul_le_mul prof.2 size (slopeVariation_nonneg G dpos.le) (mul_nonneg ratio.1.le dpos.le))
  refine ⟨y,physical,above,?_⟩
  change |-(S/V)^2*Real.log ((y-ordinaryLimit P 1 σ)/V)-_|≤_
  calc
    _ ≤ _ := abs_sub_le _ (I u) _
    _ ≤ C/S^2+(S/V)*d*D := add_le_add err perturb
    _ ≤ C/S^2+(1/S^2)*d*D := add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio.2.1 dpos.le) dn) _
    _ = _ := by ring

end SparseLienard
