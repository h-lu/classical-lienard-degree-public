module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEstimates
public import SparseLienard.RunningMinimum

@[expose] public section

/-! Finite and infinite terminal-height caps for actual inward graphs.
The squared-gap estimate also applies when no physical turn occurs on
the cut. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

/-- The squared-gap estimate stopped at the last radius of an inward
graph, with its endpoint ordinate retained as a height cap. -/
theorem InwardGraphOn.capped_suffix {q y : ℝ → ℝ} {ε a R : ℝ}
    (G : InwardGraphOn q ε (Icc a R) y) (qc : ContinuousOn q (Icc a R))
    (he : 0≤ε) (ha : 0≤a) (ar : a≤R) :
    let m := min (y R) (suffixMin q R a)
    0 ≤ m-y a ∧ (m-y a)^2 ≤ ε*(R^2-a^2) := by
  let m := min (y R) (suffixMin q R a)
  obtain ⟨v,hv,val,least⟩ := suffixMin_attained ar qc
  have inc := G.monotoneOn he ha
  have low : y a ≤ m := le_min (inc (left_mem_Icc.mpr ar) (right_mem_Icc.mpr ar) ar)
    ((inc (left_mem_Icc.mpr ar) hv hv.1).trans ((G.below v hv).le.trans_eq val))
  obtain ⟨s,hs,atS⟩ := intermediate_value_Icc ar G.continuous ⟨low,min_le_left _ _⟩
  have sub : Icc a s ⊆ Icc a R := Icc_subset_Icc_right hs.2
  let E := fun x => (m-y x)^2+ε*x^2
  have grow : MonotoneOn E (Icc a s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (((continuousOn_const.sub (G.continuous.mono sub)).pow 2).add (continuousOn_const.mul (continuousOn_id.pow 2)))
      (f' := fun x => 2*ε*x*(q x-m)/(q x-y x))
    · intro x hx
      have dy := (G.mono sub).equation x hx
      convert! ((((dy.const_sub m).pow 2)).add (((hasDerivAt_id x).pow 2).const_mul ε)).hasDerivWithinAt using 1
      have nz := (sub_pos.mpr (G.below x (sub (interior_subset hx)))).ne'
      simp only [id_eq]; field_simp [nz]; ring
    · intro x hx
      have xm := sub (interior_subset hx)
      have qm : m≤q x := (min_le_right _ _).trans (val.symm.le.trans (least x xm))
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) he) (ha.trans xm.1)) (sub_nonneg.mpr qm))
        (sub_nonneg.mpr (G.below x xm).le)
  have bound := grow (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  change (m-y a)^2+ε*a^2≤(m-y s)^2+ε*s^2 at bound
  rw [atS,sub_self,zero_pow (by decide : 2≠0),zero_add] at bound
  exact ⟨sub_nonneg.mpr low,by nlinarith only [bound,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hs.1) hs.2 2) he]⟩

/-- Lower envelope seen from radius `a` with finite terminal height at
infinity. The infimum has a lower bound along each incoming solution. -/
def cappedTailMinimum (q : ℝ → ℝ) (h a : ℝ) := min h (sInf (q '' Ici a))

theorem IncomingGraph.capped_envelope {q y : ℝ → ℝ} {ε c d K h H a R : ℝ}
    (Y : IncomingGraph q ε h y) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε) (hc : 0<c)
    (hd : 2<d) (tail : ∀ x≥K, c*x^d≤q x) (ha : 0≤a) (ar : a≤R)
    (rp : 0<R) (kr : K≤R) (cap : h≤H) (tall : 2*H≤c*R^d) :
    0≤cappedTailMinimum q h a-y a ∧
      cappedTailMinimum q h a-y a ≤ Real.sqrt (ε*(R^2-a^2))+inwardTailBound ε c d R := by
  have sub : Icc a R ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have lower (v : ℝ) (av : a≤v) : y a≤q v := by
    have G := Y.graph.mono (show Icc a v ⊆ Ici 0 from fun _ hx => ha.trans hx.1)
    exact ((G.monotoneOn he ha) (left_mem_Icc.mpr av) (right_mem_Icc.mpr av) av).trans
      (Y.graph.below v (ha.trans av)).le
  have lb : y a ∈ lowerBounds (q '' Ici a) := by rintro _ ⟨v,av,rfl⟩; exact lower v av
  have lowerTail := le_csInf ((nonempty_Ici).image q) lb
  refine ⟨sub_nonneg.mpr (le_min (Y.le_height he ha) lowerTail),?_⟩
  have cut := (Y.graph.mono sub).capped_suffix (qc.mono sub) he ha ar
  obtain ⟨v,hv,val,_⟩ := suffixMin_attained ar (qc.mono sub)
  have infle : sInf (q '' Ici a) ≤ suffixMin q R a :=
    (csInf_le ⟨y a,lb⟩ (mem_image_of_mem _ hv.1)).trans_eq val
  let B := inwardTailBound ε c d R
  have loss := Y.tail_height he hc hd rp cap tall (fun x hx => tail x (kr.trans hx))
  have capped : cappedTailMinimum q h a ≤ min (y R) (suffixMin q R a)+B := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (by linarith only [loss.2]))
      ((min_le_right _ _).trans (infle.trans (le_add_of_nonneg_right (inwardTailBound_nonneg he hc hd rp.le))))
  have epos : 0≤ε*(R^2-a^2) := mul_nonneg he (sub_nonneg.mpr (pow_le_pow_left₀ ha ar 2))
  have root := Real.sqrt_nonneg (ε*(R^2-a^2))
  have small := (sq_le_sq₀ cut.1 root).mp (by rw [Real.sq_sqrt epos]; exact cut.2)
  linarith only [small,capped]

set_option maxHeartbeats 600000 in
/-- Small gaps on a common radial strip force exponential backward
contraction. The exponent is the width in potential `u=r²/2`. -/
theorem InwardGraphOn.contract_on_strip {q y z : ℝ → ℝ} {ε a b D : ℝ} (qc : ContinuousOn q (Icc a b))
    (Y : InwardGraphOn q ε (Icc a b) y) (Z : InwardGraphOn q ε (Icc a b) z)
    (he : 0≤ε) (ha : 0≤a) (ab : a≤b) (dp : 0<D)
    (small : ∀ x ∈ Icc a b, q x-y x≤D ∧ q x-z x≤D) :
    |y a-z a| ≤ |y b-z b| *Real.exp (-(ε*(b^2-a^2)/(2*D^2))) := by
  let A := fun x => ε*x/((q x-y x)*(q x-z x))
  have ac : ContinuousOn A (Icc a b) := (continuousOn_const.mul continuousOn_id).div
    ((qc.sub Y.continuous).mul (qc.sub Z.continuous)) (fun x hx => mul_ne_zero
      (sub_pos.mpr (Y.below x hx)).ne' (sub_pos.mpr (Z.below x hx)).ne')
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
    (continuousOn_const.mul (continuousOn_id.pow 2) : ContinuousOn (fun x : ℝ => ε/(2*D^2)*x^2) (Icc a b))
    (f' := fun x => ε*x/D^2) (by
      intro x _
      convert! ((hasDerivAt_id x).pow 2).const_mul (ε/(2*D^2)) using 1
      simp; ring)
    (((continuous_const.mul continuous_id).div_const _).intervalIntegrable _ _)
  have order := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun x : ℝ => ε*x/D^2) (g := A) ab
    (((continuous_const.mul continuous_id).div_const _).intervalIntegrable _ _) (ac.intervalIntegrable_of_Icc ab)
    (fun x hx => div_le_div_of_nonneg_left (mul_nonneg he (ha.trans hx.1))
      (mul_pos (sub_pos.mpr (Y.below x hx)) (sub_pos.mpr (Z.below x hx)))
      (by simpa only [pow_two] using mul_le_mul (small x hx).1 (small x hx).2 (sub_nonneg.mpr (Z.below x hx).le) dp.le))
  change (∫ x in a..b, ε*x/D^2) ≤ ∫ x in a..b, A x at order
  change (∫ x in a..b, ε*x/D^2) = ε/(2*D^2)*b^2-ε/(2*D^2)*a^2 at I
  rw [I] at order
  have cmp : ε*(b^2-a^2)/(2*D^2) ≤ ∫ x in a..b, A x := by
    convert order using 1; ring
  have eq := congrArg abs (Y.transport ab qc Z)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at eq
  rw [eq,mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact Real.one_le_exp_iff.mpr (by change 0≤(∫ x in a..b, A x)+_; linarith)

end SparseLienard
