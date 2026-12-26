module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CalibrationResidual
public import ClassicalLienard.ExteriorMatch
import all ClassicalLienard.ExteriorMatch

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
open private rectangle_zero from ClassicalLienard.ExteriorMatch
attribute [local irreducible] field lowerHit levelLaunch jetVariation
set_option maxHeartbeats 800000

/-- Both actual exterior calibrations on a specified rectangle with
quantified action margins. Every sufficiently large radius works. -/
theorem double_match_rectangle {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (jp : 1<j) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (Δ : ℝ) {H u : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    (up : 1<u) (target : crest m P.leadingCoeff u=0) {a b d e : ℝ} (ab : a<b) (dp : 0<d) (ep : 0<e)
    (left : ∀ θ∈Icc (-d) d, jetVariation P m j u (a,θ)≤ -e)
    (right : ∀ θ∈Icc (-d) d, e≤jetVariation P m j u (b,θ)) :
    ∀ᶠ R : ℝ in atTop, ∃ w∈Ioo a b ×ˢ Ioo (-d) d,
      referenceHeight P m j (P.coeff j) R H 1 w=referenceHeight P m j (P.coeff j) R H (-1) w ∧
      levelLaunch P m j (P.coeff j) 1 R D.left D.right w Δ=levelLaunch P m j (P.coeff j) (-1) R D.left D.right w 0 := by
  let B := P.coeff j
  let M := max (max |a| |b|) d
  let box := Icc a b ×ˢ Icc (-d) d
  let wide := Icc (-M) M ×ˢ Icc (-M) M
  have incl : box⊆wide := by
    apply Set.prod_mono
    · exact Icc_subset_Icc (by dsimp [M]; linarith only [neg_abs_le a,le_max_left |a| |b|,le_max_left (max |a| |b|) d])
        ((le_abs_self b).trans ((le_max_right ..).trans (le_max_left ..)))
    · exact Icc_subset_Icc (neg_le_neg (le_max_right ..)) (le_max_right ..)
  have rh {σ : ℝ} (side : σ=1 ∨ σ= -1) := reference_continuous degree (by omega) jm even zero focus B M σ side hp D
  have sel {σ : ℝ} (side : σ=1 ∨ σ= -1) := level_selection degree (by omega) jm even cp zero focus B M |Δ| σ side hp D
  filter_upwards [reference_difference degree (by omega) jm even jo jp cp nz high zero focus M hp D dp,
    calibration_residual degree gm jm jp even jo cp nz high zero focus M Δ hp D up target ep,rh (.inl rfl),rh (.inr rfl),
    sel (.inl rfl),sel (.inr rfl),eventually_gt_atTop (0:ℝ)] with R ref action cP cM sP sM rp
  let h := fun σ => referenceHeight P m j B R H σ
  let k := fun σ w => levelLaunch P m j B σ R D.left D.right w
  let g := fun σ y w => h σ w-k σ w y
  let μ := -((R/R^m)^2)/(2/R^(m-j))
  let F := fun w => μ*Real.log (g 1 Δ w/g (-1) 0 w)
  let G := fun w => R^(m-j)*(h 1 w-h (-1) w)
  have out (w : ℝ×ℝ) (hw : w∈box) : 0<g 1 Δ w ∧ 0<g (-1) 0 w ∧ |F w-jetVariation P m j u w|<e :=
    action w (incl hw)
  have gP : ContinuousOn (g 1 Δ) box := (cP.sub (sP.1 Δ le_rfl)).mono incl
  have gM : ContinuousOn (g (-1) 0) box := (cM.sub (sM.1 0 (by simp))).mono incl
  have fc : ContinuousOn F box := continuousOn_const.mul
    (Real.continuousOn_log.comp (gP.div gM (fun w hw => (out w hw).2.1.ne'))
      (fun w hw => (div_pos (out w hw).1 (out w hw).2.1).ne'))
  have gc : ContinuousOn G box := continuousOn_const.mul ((cP.sub cM).mono incl)
  have r (w : ℝ×ℝ) (hw : w∈box) : |G w-2*w.2|<d := ref w (incl hw)
  have dd := (neg_lt_self dp).le
  obtain ⟨w,hw,fz,gz⟩ := rectangle_zero F G ab (neg_lt_self dp) fc gc
    (fun θ hθ => by linarith only [(abs_lt.mp (out (a,θ) ⟨left_mem_Icc.mpr ab.le,hθ⟩).2.2).2,left θ hθ])
    (fun θ hθ => by linarith only [(abs_lt.mp (out (b,θ) ⟨right_mem_Icc.mpr ab.le,hθ⟩).2.2).1,right θ hθ])
    (fun x hx => by have v := (abs_lt.mp (r (x,-d) ⟨hx,left_mem_Icc.mpr dd⟩)).2; dsimp only at v; linarith only [v,dp])
    (fun x hx => by have v := (abs_lt.mp (r (x,d) ⟨hx,right_mem_Icc.mpr dd⟩)).1; dsimp only at v; linarith only [v,dp])
  have same := sub_eq_zero.mp ((mul_eq_zero.mp gz).resolve_left (pow_pos rp (m-j)).ne')
  refine ⟨w,hw,same,?_⟩
  have mn : μ≠0 := div_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos (div_pos rp (pow_pos rp m))).ne') (div_pos (by norm_num) (pow_pos rp _)).ne'
  have lz := (mul_eq_zero.mp fz).resolve_left mn
  have signs := out w ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2⟩
  have eq : g 1 Δ w/g (-1) 0 w=1 := Real.log_injOn_pos (mem_Ioi.mpr (div_pos signs.1 signs.2.1)) (mem_Ioi.mpr zero_lt_one) (lz.trans Real.log_one.symm)
  have equal := (div_eq_one_iff_eq signs.2.1.ne').mp eq
  change h 1 w-k 1 w Δ=h (-1) w-k (-1) w 0 at equal
  change k 1 w Δ=k (-1) w 0
  linarith only [same,equal]

theorem variation_strictMono {m j g : ℕ} (hm : 6 ≤ m) (exps : m=j+g) (gap : g=1 ∨ g=3)
    {c : ℝ} (cp : 0<c) (b : ℝ) {v : ℝ} (vp : 1<v) :
    StrictMono (fun t => variation m j c b t v) := by
  let W := exteriorWeight m g c
  let p := 2-(g:ℝ)+2
  let B := b*(2-(g:ℝ))
  have pp : 0<p := by rcases gap with rfl|rfl <;> norm_num [p]
  have pos (z : ℝ) (zp : 1<z) : 0<W z := by
    have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have zp' := zero_lt_one.trans zp
    exact mul_pos (mul_pos (mul_pos mp cp) (pow_pos zp' _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr (one_lt_pow₀ zp (by decide)).ne))
  intro lo hi lt
  simp only [variation_eq hm exps gap,exteriorVariation]
  change (∫ z in (1:ℝ)..v,W z*(B+p*lo*z^2)) < ∫ z in (1:ℝ)..v,W z*(B+p*hi*z^2)
  have cc (t : ℝ) : Continuous (fun z : ℝ => W z*(B+p*t*z^2)) := by dsimp [W,exteriorWeight]; fun_prop
  have strict (z : ℝ) (zp : 1<z) : W z*(B+p*lo*z^2)<W z*(B+p*hi*z^2) :=
    mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt pp) (sq_pos_of_pos (zero_lt_one.trans zp))) B) (pos z zp)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt vp (cc lo).continuousOn (cc hi).continuousOn
    (fun z hz => (strict z hz.1).le) ⟨v,right_mem_Icc.mpr vp.le,strict v vp⟩

end ClassicalLienard.Cap

