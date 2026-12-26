module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreEnvelope
import all ClassicalLienard.CoreCapture

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open private core_tilt_bound from ClassicalLienard.CoreCapture

/-- A focus cone with slope 3/2 in units of the restoring frequency
forces a uniform negative axis intercept at all entrance heights. -/
theorem axis_cone_on {q y : ℝ → ℝ} {ρ R : ℝ} (G : InwardGraphOn q (ρ^2) (Icc 0 R) y)
    (rp : 0<ρ) (Rpos : 0<R) (cone : ∀ x∈Icc 0 R, q x ≤ (3/2)*ρ*x) :
    ρ*(R/Real.exp 24) ≤ -y 0 := by
  let t := R/Real.exp 24
  have tpos : 0<t := div_pos Rpos (Real.exp_pos _)
  have tr : t<R := div_lt_self Rpos (Real.one_lt_exp_iff.mpr (by norm_num))
  let w := fun x => y x/(ρ*x)
  let z := fun x => w x-Real.log x/6
  have gcont := G.continuous.mono (Icc_subset_Icc_left tpos.le)
  have den (x : ℝ) (hx : x∈Icc t R) : 0<ρ*x := mul_pos rp (tpos.trans_le hx.1)
  have wc : ContinuousOn w (Icc t R) := gcont.div (continuous_const.mul continuous_id).continuousOn (fun x hx => (den x hx).ne')
  have zc : ContinuousOn z (Icc t R) := wc.sub ((Real.continuousOn_log.mono (show Icc t R⊆{(0:ℝ)}ᶜ from fun x hx => (tpos.trans_le hx.1).ne')).div_const 6)
  by_contra! fail
  have low (x : ℝ) (hx : x∈Icc t R) : -1<w x := by
    apply (lt_div_iff₀ (den x hx)).mpr
    have ord := G.monotoneOn (sq_nonneg ρ) le_rfl
      (left_mem_Icc.mpr Rpos.le) ⟨tpos.le.trans hx.1,hx.2⟩ (tpos.le.trans hx.1)
    linarith only [fail,ord,mul_le_mul_of_nonneg_left hx.1 rp.le]
  have high (x : ℝ) (hx : x∈Icc t R) : w x<3/2 := by
    apply (div_lt_iff₀ (den x hx)).mpr
    linarith only [G.below x ⟨tpos.le.trans hx.1,hx.2⟩,cone x ⟨tpos.le.trans hx.1,hx.2⟩]
  have mono : MonotoneOn z (Icc t R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) zc
      (f':=fun x => (ρ*x/(q x-y x)-w x-1/6)/x)
    · intro x hx
      rw [interior_Icc] at hx
      have xp := tpos.trans hx.1
      have yd := G.equation x (show x∈interior (Icc (0:ℝ) R) by rw [interior_Icc]; exact ⟨xp,hx.2⟩)
      have wd := yd.div (((hasDerivAt_id x).const_mul ρ)) (mul_pos rp xp).ne'
      convert! (wd.sub ((Real.hasDerivAt_log xp.ne').div_const 6)).hasDerivWithinAt using 1
      dsimp only [w,id_eq]
      field_simp [(sub_pos.mpr (G.below x ⟨xp.le,hx.2.le⟩)).ne',rp.ne',xp.ne']
    · intro x hx
      have h := interior_subset hx
      have xp := tpos.trans_le h.1
      apply div_nonneg _ xp.le
      have dp := sub_pos.mpr (G.below x ⟨xp.le,h.2⟩)
      have clip := cone x ⟨xp.le,h.2⟩
      have u := high x h
      have v := low x h
      have wd : w x*(ρ*x)=y x := div_mul_cancel₀ _ (den x h).ne'
      have cmp : 1/(3/2-w x) ≤ ρ*x/(q x-y x) := by
        apply (div_le_div_iff₀ (sub_pos.mpr u) dp).mpr
        linarith only [clip,wd]
      have num : w x+1/6≤1/(3/2-w x) := by
        apply (le_div_iff₀ (sub_pos.mpr u)).mpr
        nlinarith only [sq_nonneg (w x-3/4),v]
      linarith only [cmp,num]
  have bound := mono (left_mem_Icc.mpr tr.le) (right_mem_Icc.mpr tr.le) tr.le
  have logt : Real.log t=Real.log R-24 := by dsimp only [t]; rw [Real.log_div Rpos.ne' (Real.exp_ne_zero _),Real.log_exp]
  dsimp only [z] at bound
  rw [logt] at bound
  linarith only [bound,low t (left_mem_Icc.mpr tr.le),high R (right_mem_Icc.mpr tr.le)]

theorem incoming_axis_cone {q y : ℝ → ℝ} {ρ R Y : ℝ} (G : IncomingGraph q (ρ^2) Y y)
    (rp : 0<ρ) (Rpos : 0<R) (cone : ∀ x∈Icc 0 R, q x ≤ (3/2)*ρ*x) :
    ρ*(R/Real.exp 24) ≤ -y 0 :=
  axis_cone_on (G.graph.mono Icc_subset_Ici_self) rp Rpos cone

/-- A compact Lipschitz bound for the profile supplies an explicit
lower bound for q-y at every positive radius. It also bounds y' at
folds without dividing by the derivative of the radial profile. -/
theorem radial_floor_on {q y : ℝ → ℝ} {ε R K : ℝ} (G : InwardGraphOn q ε (Icc 0 (2*R)) y)
    (ep : 0<ε) (small : ε≤1) (one : 1≤K) (rp : 0<R)
    (rise : ∀ x∈Icc 0 (2*R), ∀ z∈Icc x (2*R), q z-q x≤K*(z-x)) :
    ∀ x∈Ioc 0 R, ε*x/(4*K)≤q x-y x := by
  intro x hx
  have kp := zero_lt_one.trans_le one
  let u := ε*x/(4*K^2)
  have up : 0<u := div_pos (mul_pos ep hx.1) (by positivity)
  have size : u*(4*K^2)=ε*x := div_mul_cancel₀ _ (by positivity)
  have ux : u≤x := by
    apply (div_le_iff₀ (by positivity : 0<(4:ℝ)*K^2)).mpr
    have a : 1≤4*K^2 := by nlinarith only [one,sq_nonneg (K-1)]
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right small hx.1.le : ε*x≤x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left a hx.1.le)
  let b := x+u
  have xb : x<b := lt_add_of_pos_right _ up
  have br : b≤2*R := by dsimp [b]; linarith only [ux,hx.2]
  have sub : Icc x b⊆Icc 0 (2*R) := Icc_subset_Icc hx.1.le br
  have d (z : ℝ) (hz : z∈Ioo x b) := G.equation z
    (show z∈interior (Icc (0:ℝ) (2*R)) by rw [interior_Icc]; exact ⟨hx.1.trans hz.1,hz.2.trans_le br⟩)
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope y (fun z => ε*z/(q z-y z)) xb (G.continuous.mono sub) d
  have gap := sub_pos.mpr (G.below v (sub (Ioo_subset_Icc_self hv)))
  have eq' : ε*v*u=(y b-y x)*(q v-y v) := by
    rw [show b-x=u by dsimp [b]; ring] at eq
    exact (div_eq_div_iff gap.ne' up.ne').mp eq
  have ord := (G.mono sub).monotoneOn ep.le hx.1.le (left_mem_Icc.mpr xb.le) (Ioo_subset_Icc_self hv) hv.1.le
  have caps (z : ℝ) (hz : z∈Icc x b) : q z-q x≤K*u := by
    apply (rise x ⟨hx.1.le,hx.2.trans (by linarith)⟩ z ⟨hz.1,hz.2.trans br⟩).trans
    apply mul_le_mul_of_nonneg_left _ kp.le
    have zb : z≤x+u := hz.2
    linarith only [zb]
  by_contra! wrong
  have units : ε*x/(4*K)=K*u := by dsimp [u]; field_simp
  rw [units] at wrong
  have gsmall : q v-y v<2*K*u := by linarith only [caps v (Ioo_subset_Icc_self hv),ord,wrong]
  have ysmall : y b-y x<2*K*u := by
    linarith only [caps b (right_mem_Icc.mpr xb.le),G.below b (sub (right_mem_Icc.mpr xb.le)),wrong]
  have square := mul_lt_mul_of_pos_right ysmall gap
  have scalar := mul_lt_mul_of_pos_left gsmall (show 0<2*K*u by positivity)
  have lb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.1.le ep.le) up.le
  nlinarith only [square.trans scalar,eq',lb,congrArg (· * u) size]

theorem incoming_radial_floor {q y : ℝ → ℝ} {ε R K Y : ℝ} (G : IncomingGraph q ε Y y)
    (ep : 0<ε) (small : ε≤1) (one : 1≤K) (rp : 0<R)
    (rise : ∀ x∈Icc 0 (2*R), ∀ z∈Icc x (2*R), q z-q x≤K*(z-x)) :
    ∀ x∈Ioc 0 R, ε*x/(4*K)≤q x-y x :=
  radial_floor_on (G.graph.mono Icc_subset_Ici_self) ep small one rp rise

/-- Uniform axis bound, including the most adverse allowed linear tilt,
for the classical normalized core and every prescribed real ordinate. -/
theorem core_axis_floor_on {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0) :
    ∃ C>0, ∀ ρ∈Ioc (0:ℝ) 1, ∀ a∈Icc (-1:ℝ) 0, ∀ σ, σ=1 ∨ σ= -1 →
      ∀ (y : ℝ → ℝ), InwardGraphOn (fun x => (tilt P (a*ρ)).eval (σ*x)) (ρ^2) (Icc 0 ρ) y →
        C*ρ^2≤ -y 0 := by
  obtain ⟨D,factor⟩ := (double_zero_iff P).mpr ⟨zero,slope⟩
  obtain ⟨B,bound⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn D.continuous.continuousOn
  let M := |B|+1
  have mp : 0<M := by dsimp [M]; positivity
  refine ⟨1/(2*M*Real.exp 24),by positivity,?_⟩
  intro ρ hr a ha σ side y G
  let R := ρ/(2*M)
  have rp : 0<R := div_pos hr.1 (by positivity)
  have r1 : R≤1 := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*M)).mpr
    dsimp [M]; linarith only [hr.2,abs_nonneg B]
  have cone (x : ℝ) (hx : x∈Icc 0 R) : (tilt P (a*ρ)).eval (σ*x)≤3/2*ρ*x := by
    have bound' := (abs_le.mp (core_tilt_bound P hr.1.le ha side hx.1)).2
    have ix : σ*x∈Icc (-1:ℝ) 1 := by
      rcases side with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> constructor <;> linarith only [hx.1,hx.2.trans r1]
    have co := bound _ ix
    rw [Real.norm_eq_abs] at co
    have k : D.eval (σ*x)≤M := (le_abs_self _).trans (co.trans (by dsimp [M]; linarith only [le_abs_self B]))
    have sqr : (σ*x)^2=x^2 := by rcases side with rfl|rfl <;> simp
    have cap : P.eval (σ*x)≤M*x^2 := by
      rw [factor,eval_mul,eval_pow,eval_X,sqr,mul_comm]
      exact mul_le_mul_of_nonneg_right k (sq_nonneg x)
    have xr := (le_div_iff₀ (by positivity : 0<(2:ℝ)*M)).mp hx.2
    nlinarith only [bound',cap,mul_le_mul_of_nonneg_right xr hx.1]
  have rρ : R≤ρ := by
    apply (div_le_iff₀ (by positivity : 0<2*M)).mpr
    have large : 1≤2*M := by dsimp [M]; linarith only [abs_nonneg B]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left large hr.1.le
  have floor := axis_cone_on (G.mono (Icc_subset_Icc_right rρ)) hr.1 rp cone
  convert! floor using 1
  dsimp only [R]; ring

theorem core_incoming_axis_floor {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0) :
    ∃ C>0, ∀ ρ∈Ioc (0:ℝ) 1, ∀ a∈Icc (-1:ℝ) 0, ∀ σ, σ=1 ∨ σ= -1 →
      ∀ (Y : ℝ) (y : ℝ → ℝ), IncomingGraph (fun x => (tilt P (a*ρ)).eval (σ*x)) (ρ^2) Y y →
        C*ρ^2≤ -y 0 := by
  obtain ⟨C,cp,floor⟩ := core_axis_floor_on zero slope
  exact ⟨C,cp,fun ρ hr a ha σ s _ y G => floor ρ hr a ha σ s y (G.graph.mono Icc_subset_Ici_self)⟩

end ClassicalLienard

