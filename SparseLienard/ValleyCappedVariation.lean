module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyMinimum
public import SparseLienard.VariationIntegral
public import SparseLienard.TrackedValleyArcs
public import SparseLienard.PolynomialIncomingRate

public section

/-! The actual capped incoming action of a one-valley profile has the
printed first variation, including the moving landing contribution.
Perturbed profiles may have extra critical radii near the axis. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

private theorem valley_variation_on_long_cut {E Q R g k w : ℝ[X]} {p c a A h v : ℝ}
    (S : OneValley E.eval p c) (aa : a∈Ioo 0 p) (level : E.eval a=E.eval c)
    (ez : E.eval 0=0) (qz : Q.eval 0=0) (cz : g.eval c=0) (hp : 0<h) (reg : E.eval c≠h) (vp : 0<v)
    (vh : E.eval v=h) (lowV : h<E.eval c → v∈Icc 0 p) (highV : ¬h<E.eval c → c<v)
    (ca : c<A) (vA : v<A) (above : h<E.eval A) (gd : ∀ x, E.derivative.eval x=x*g.eval x)
    (kd : ∀ x, Q.derivative.eval x=x*k.eval x) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => cappedInwardAction (perturbedProfile E Q R (t,s t)) (perturbedPolynomial g k w (t,s t)) h A)
      (oneValleyVariations E g Q p c h).2 0 := by
  let χ := valleyCapJet E Q a c h
  let m := profileCap E Q R 0 h A
  have ac := aa.2.trans S.crest_lt_floor
  have ap := vp.trans vA
  have am : a∈Icc 0 p := ⟨aa.1.le,aa.2.le⟩
  have zeroFoot : valleyFoot a c 0=0 := by simp [valleyFoot,aa.1]
  have endFoot : valleyFoot a c A=A := by simp [valleyFoot,ca.le]
  have ends : χ 0=Q.eval 0 ∧ m 0=0 ∧ χ A=0 ∧ m A=h := by
    have z := S.cap_at_radius (Q := Q) (R := R) (h := h) aa level ca.le (left_mem_Icc.mpr ap.le)
    have e := S.cap_at_radius (Q := Q) (R := R) (h := h) aa level ca.le (right_mem_Icc.mpr ap.le)
    simp only [zeroFoot,ez,min_eq_right hp.le] at z
    simp only [endFoot,min_eq_left above.le] at e
    exact ⟨by simp [χ,valleyCapJet,zeroFoot,ez,hp],z,by simp [χ,valleyCapJet,endFoot,above.not_gt],e⟩
  have d := cappedInwardAction_variation (E := E) (Q := Q) (R := R) g k w ap.le sd sz
    (S.cap_deriv_at_radius aa level ca.le (right_mem_Icc.mpr ap.le) (ac.trans ca).ne'
      (by rw [endFoot]; exact above.ne') sd sz)
    (S.cap_deriv_at_radius aa level ca.le (left_mem_Icc.mpr ap.le) aa.1.ne
      (by rw [zeroFoot,ez]; exact hp.ne) sd sz)
    (S.cap_deriv_ae aa level ca.le reg sd sz)
  change HasDerivAt _ (inwardWeightedAction χ g A+inwardWeightedAction m k A) 0 at d
  have evalAt (x : ℝ) (hx : x∈Icc 0 A) :
      χ x=(if E.eval (valleyFoot a c x)<h then Q.eval (valleyFoot a c x) else 0) ∧
      m x=min h (E.eval (valleyFoot a c x)) := ⟨rfl,S.cap_at_radius aa level ca.le hx⟩
  have follow (x : ℝ) (hx : x∈Icc 0 A) (foot : valleyFoot a c x=x) (below : E.eval x<h) :
      χ x=Q.eval x ∧ m x=E.eval x := by
    simpa only [foot,ite_eq_left below,min_eq_right below.le] using evalAt x hx
  have capped (x : ℝ) (hx : x∈Icc 0 A) (past : h<E.eval (valleyFoot a c x)) : χ x=0 ∧ m x=h := by
    simpa only [ite_eq_right past.not_gt,min_eq_left past.le] using evalAt x hx
  have qzero : Q.eval 0*g.eval 0=0 := by rw [qz,zero_mul]
  have U0 : radialVariation g Q 0=0 := by simp [radialVariation]
  by_cases low : h<E.eval c
  · have vm := lowV low
    have va : v<a := by
      by_contra no
      have := S.firstRise.monotoneOn am vm (le_of_not_gt no); linarith only [this,vh,level,low]
    have rise := VariationIntegral.rise (χ := χ) (m := m) vp.le gd kd (fun x hx => follow x
      ⟨hx.1.le,(hx.2.trans vA).le⟩ (by simp [valleyFoot,hx.2.trans va])
      ((S.firstRise ⟨hx.1.le,hx.2.le.trans vm.2⟩ vm hx.2).trans_eq vh))
    have flat := VariationIntegral.flat g k (χ := χ) (m := m) vA.le (u := 0) (v := h) (by
      intro x hx
      apply capped x ⟨(vp.trans hx.1).le,hx.2.le⟩
      by_cases pre : x<a
      · simp only [valleyFoot,pre,true_or,ite_true]
        rw [← vh]; exact S.firstRise vm ⟨(vp.trans hx.1).le,(pre.trans aa.2).le⟩ hx.1
      · by_cases post : c≤x
        · simp only [valleyFoot,post,or_true,ite_true]
          exact low.trans_le (S.lastRise.monotoneOn (Set.mem_Ici.mpr (le_refl c)) post post)
        · simpa [valleyFoot,pre,post] using low)
    have total := (rise.append flat).weighted
    rw [ends.1,ends.2.1,ends.2.2.1,ends.2.2.2,vh,ez,U0,qzero] at total
    have val := S.initial_values (g := g) (Q := Q) vm (vh.trans_lt low)
    rw [vh] at val; rw [val]; exact d.congr_deriv (by dsimp; linarith only [total])
  · have cv := highV low
    have ch := lt_of_le_of_ne (le_of_not_gt low) reg
    have first := VariationIntegral.rise (χ := χ) (m := m) aa.1.le gd kd (fun x hx => follow x
      ⟨hx.1.le,(hx.2.trans (ac.trans ca)).le⟩ (by simp [valleyFoot,hx.2])
      ((S.firstRise ⟨hx.1.le,(hx.2.trans aa.2).le⟩ am hx.2).trans (level.trans_lt ch)))
    have flat := VariationIntegral.flat g k (χ := χ) (m := m) ac.le (u := Q.eval c) (v := E.eval c) (by
      intro x hx
      simpa only [valleyFoot,hx.1.not_gt,hx.2.not_ge,or_self,ite_false,ite_eq_left ch,min_eq_right ch.le] using
        evalAt x ⟨(aa.1.trans hx.1).le,(hx.2.trans ca).le⟩)
    have second := VariationIntegral.rise (χ := χ) (m := m) cv.le gd kd (fun x hx => follow x
      ⟨(aa.1.trans (ac.trans hx.1)).le,(hx.2.trans vA).le⟩ (by simp [valleyFoot,hx.1.le])
      ((S.lastRise hx.1.le cv.le hx.2).trans_eq vh))
    have tail := VariationIntegral.flat g k (χ := χ) (m := m) vA.le (u := 0) (v := h) (by
      intro x hx
      apply capped x ⟨(vp.trans hx.1).le,hx.2.le⟩
      have cx := (cv.trans hx.1).le
      simp only [valleyFoot,cx,or_true,ite_true]
      rw [← vh]; exact S.lastRise cv.le cx hx.1)
    have total := (((first.append flat).append second).append tail).weighted
    rw [ends.1,ends.2.1,ends.2.2.1,ends.2.2.2,vh,ez,U0,qzero,cz,level] at total
    have iv := branchInverse_at S.lastRise.injOn (show v∈Ici c from cv.le)
    have ia := branchInverse_at S.firstRise.injOn am
    rw [vh] at iv; rw [level] at ia
    apply d.congr_deriv
    simp only [oneValleyVariations,low,ite_false,iv,ia]; split <;> dsimp <;> linarith only [total]

/-- First variation of the literal capped action on any shared cut beyond
the compact test window. The proof differentiates the minimum value and
integrates its selected branches on the unperturbed profile. -/
theorem OneValley.incoming_action_variation {E Q R g k w : ℝ[X]} {p c a A test h : ℝ}
    (S : OneValley E.eval p c) (aa : a∈Ioo 0 p) (level : E.eval a=E.eval c)
    (ez : E.eval 0=0) (qz : Q.eval 0=0) (cz : g.eval c=0) (tail : Tendsto E.eval atTop atTop)
    (hp : 0<h) (hc : h≠E.eval c) (ht : h ≤ test) (cut : AboveHeightCut E Q R test A)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => cappedInwardAction (perturbedProfile E Q R (t,s t))
      (perturbedPolynomial g k w (t,s t)) h A) (oneValleyVariations E g Q p c h).2 0 := by
  obtain ⟨v,vp,vh,low,high⟩ := S.positive_test_radius hp ez hc tail
  let T := max A (max c v)+1
  have atT : A≤T := (le_max_left A (max c v)).trans (le_add_of_nonneg_right zero_le_one)
  have cT : c<T := (le_max_left c v).trans_lt ((le_max_right A (max c v)).trans_lt (lt_add_one _))
  have vT : v<T := (le_max_right c v).trans_lt ((le_max_right A (max c v)).trans_lt (lt_add_one _))
  have tall := ht.trans_lt (cut.2 (0,0) (by norm_num) (by norm_num) _ atT)
  have good := valley_variation_on_long_cut (R := R) (w := w) S aa level ez qz cz hp hc.symm vp vh low high cT vT
    (by simpa [perturbedProfile] using tall) gd kd sd sz
  apply good.congr_of_eventuallyEq
  have sLim : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [sz] using sd.continuousAt.tendsto
  filter_upwards [(continuousAt_id (x := (0:ℝ))).abs.eventually_lt continuousAt_const (by norm_num : |(0:ℝ)|<1),
    sLim.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1)] with t t1 s1
  have smooth : ContDiff ℝ 1 (perturbedProfile E Q R (t,s t)) := by
    rw [← funext (perturbedPolynomial_eval E Q R (t,s t))]
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (perturbedPolynomial E Q R (t,s t)) 1
  exact (capped_action_cut _ smooth (zero_le_one.trans cut.1) atT
    (fun x hx => ht.trans (cut.2 (t,s t) t1.le s1.le x hx).le)).symm

end SparseLienard
