module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteLaplace
public import ClassicalLienard.CoreCutEnergy

public section

noncomputable section
namespace ClassicalLienard
open Set Filter SparseLienard
open scoped Topology

private theorem clip_distance {a b c d x : ℝ} (ab : a≤b) (h : x∈Icc c d) :
    |max a (min b x)-x|≤|a-c|+|b-d| := by
  by_cases lo : x<a
  · rw [min_eq_right (lo.le.trans ab),max_eq_left lo.le,abs_of_pos (sub_pos.mpr lo)]
    linarith only [le_abs_self (a-c),abs_nonneg (b-d),h.1]
  · by_cases hi : b<x
    · rw [min_eq_left hi.le,max_eq_right ab,abs_of_neg (sub_neg.mpr hi)]
      linarith only [neg_le_abs (b-d),abs_nonneg (a-c),h.2]
    · rw [min_eq_right (le_of_not_gt hi),max_eq_right (le_of_not_gt lo),sub_self,abs_zero]
      positivity

private theorem clip_mem {a b x : ℝ} (ab : a≤b) : max a (min b x)∈Icc a b :=
  ⟨le_max_left ..,max_le ab (min_le_left ..)⟩

/-- A finite physical Laplace integral with moving, convergent
endpoints has the minimum of its limiting continuous action as
its logarithmic rate. The approximation is needed on the actual
moving interval, including turns corresponding to interior launches. -/
theorem moving_laplace_rate {ι : Type*} {l : Filter ι} {ε A B E V : ι → ℝ} {I : ℝ → ℝ}
    {a b v R K : ℝ} (ab : a<b) (a0 : 0≤a) (bR : b≤R) (vMem : v∈Icc a b)
    (kp : 0≤K) (lip : ∀ x∈Icc 0 R, ∀ y∈Icc 0 R, |I x-I y|≤K*|x-y|)
    (least : ∀ x∈Icc a b, I v≤I x)
    (ep : ∀ᶠ i in l, 0<ε i) (e0 : Tendsto ε l (𝓝 0)) (aLim : Tendsto A l (𝓝 a))
    (bLim : Tendsto B l (𝓝 b)) (err : Tendsto E l (𝓝 0))
    (data : ∀ᶠ i in l, 0≤A i ∧ B i≤R ∧ ∃ J : ℝ → ℝ, ContinuousOn J (Icc (A i) (B i)) ∧
      (∀ u∈Icc (A i) (B i), |ε i*J u-I u|≤E i) ∧ V i=∫ u in A i..B i, Real.exp (-J u)) :
    Tendsto (fun i => -ε i*Real.log (V i)) l (𝓝 (I v)) := by
  let D := fun i => |A i-a|+|B i-b|
  have smallD : Tendsto D l (𝓝 0) := by simpa [D] using (aLim.sub_const a).abs.add (bLim.sub_const b).abs
  have len := (e0.eventually_lt (bLim.sub aLim) (sub_pos.mpr ab)).mono (fun _ h => h.le)
  let L := max 1 R
  have log := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).comp (tendsto_nhdsWithin_iff.mpr ⟨e0,ep⟩)
  have unit : Tendsto (fun i => Real.log (ε i)*ε i) l (𝓝 0) := by simpa only [Real.rpow_one,Function.comp_def] using log
  have lg0 : Tendsto (fun i => ε i*|Real.log (ε i)|) l (𝓝 0) := by
    apply (show Tendsto (fun i => |Real.log (ε i)*ε i|) l (𝓝 0) by simpa using unit.abs).congr'
    filter_upwards [ep] with i hi
    rw [abs_mul,abs_of_pos hi,mul_comm]
  have right : Tendsto (fun i => (E i+K*D i)+K*ε i+(ε i*|Real.log (ε i)|+ε i*Real.log L)) l (𝓝 0) := by
    simpa using ((err.add (smallD.const_mul K)).add (e0.const_mul K)).add (lg0.add (e0.mul_const (Real.log L)))
  rw [Metric.tendsto_nhds]
  intro δ dp
  filter_upwards [data,ep,len,right.eventually_lt_const dp] with i good hp long bound
  obtain ⟨lo,hi,J,jc,close,ident⟩ := good
  have ordered : A i≤B i := by linarith only [hp,long]
  have sub : Icc (A i) (B i)⊆Icc 0 R := Icc_subset_Icc lo hi
  have fixed : Icc a b⊆Icc 0 R := Icc_subset_Icc a0 bR
  let x := max (A i) (min (B i) v)
  have xIn : x∈Icc (A i) (B i) := clip_mem ordered
  have vx : |x-v|≤D i := clip_distance ordered vMem
  have lower (u : ℝ) (hu : u∈Icc (A i) (B i)) : I v-(E i+K*D i)≤ε i*J u := by
    let w := max a (min b u)
    have iw : w∈Icc a b := clip_mem ab.le
    have d : |w-u|≤D i := by simpa [w,D,abs_sub_comm a,abs_sub_comm b] using clip_distance ab.le hu
    have lc := (lip w (fixed iw) u (sub hu)).trans (mul_le_mul_of_nonneg_left d kp)
    linarith only [(abs_le.mp (close u hu)).1,(abs_le.mp lc).2,least w iw]
  have upper (u : ℝ) (hu : u∈Icc (A i) (B i)) (near : |u-x|≤ε i) : ε i*J u≤I v+(E i+K*D i)+K*ε i := by
    have dist := (abs_sub_le u x v).trans (add_le_add near vx)
    have cmp := (lip u (sub hu) v (fixed vMem)).trans (mul_le_mul_of_nonneg_left dist kp)
    linarith only [(abs_le.mp (close u hu)).2,(abs_le.mp cmp).2]
  have lap := finite_laplace_sandwich_on_cut (le_max_left 1 R) hp long
    (show B i-A i≤ max 1 R from (sub_le_self _ lo).trans (hi.trans (le_max_right ..))) xIn kp jc lower upper
  rw [Real.dist_eq,ident]
  apply lap.trans_lt
  change _ < δ
  simpa only [mul_add,L] using bound

end ClassicalLienard

