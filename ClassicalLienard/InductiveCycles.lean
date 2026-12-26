module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.StageTransfer
import all ClassicalLienard.SeedWindows

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard SignType
open scoped Topology
open private strict_snoc from ClassicalLienard.SeedWindows

private theorem signed_reference {value s v : ℝ} (unit : s=1 ∨ s= -1) (vp : 0<v)
    (sgn : sign value=sign (-(-s*v))) : 0<s*value := by
  rcases unit with rfl|rfl
  · simp only [neg_one_mul,neg_neg,sign_pos vp] at sgn
    rw [one_mul]; exact sign_eq_one_iff.mp sgn
  · simp only [neg_neg,one_mul,sign_neg (neg_neg_of_pos vp)] at sgn
    rw [neg_one_mul]; exact neg_pos.mpr (sign_eq_neg_one_iff.mp sgn)

/-- A single infinitesimal tilt can put the reference on either side,
as needed by the parity of the number of earlier samples. -/
theorem core_windows_retaining {P : ℝ[X]} {η L a T : ℝ} {n : ℕ} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) (ep : 0<η) (lp : 0<L)
    (ar : a∈Ioo (-1:ℝ) 0) (tp : 0<T) (Y : Fin n → ℝ) (yp : ∀ i, 0<Y i) (ord : StrictMono Y) (yt : ∀ i, Y i<T)
    (closed : displacement (quadraticCore P η L a) (verticalScale η L*T)=0)
    (signs : ∀ i, 0<(-1:ℝ)^i.val*displacement (quadraticCore P η L a) (verticalScale η L*Y i)) :
    ∀ (care : ℝ → Prop), (∀ᶠ b in 𝓝 a, care b) → ∃ b∈Ioo (-1:ℝ) 0, care b ∧ Nonempty (Windows (quadraticCore P η L b) n) := by
  intro care keep
  let F := quadraticCore P η L a
  let Z := verticalScale η L
  let h := fun i => Z*Y i
  let H := Z*T
  have zp : 0<Z := div_pos (sq_pos_of_pos lp) ep
  have hp := mul_pos zp tp
  have flies (u : ℝ) (rot : u∈Icc (-1:ℝ) 0) (y : ℝ) (pos : 0<y) : Bilateral (quadraticCore P η L u) y :=
    core_bilateral zero slope deg even top ep lp rot pos
  have init (i : Fin n) : Bilateral F (h i) := flies _ (Ioo_subset_Icc_self ar) _ (mul_pos zp (yp i))
  have ref : Bilateral F H := flies _ (Ioo_subset_Icc_self ar) _ hp
  have fz : F.eval 0=0 := by simp [F,core_eval,zero]
  have near := detune_references fz (r:=1) (fun _ => H) h (fun _ => ref) (fun _ => closed) init
    (fun i => (mul_ne_zero_iff.mp (signs i).ne').2)
  let s := (-1:ℝ)^n
  let d := fun v : ℝ => -s*v
  have dl : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have idlim : Tendsto (fun v : ℝ => v) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [d,mul_zero] using idlim.const_mul (-s)
  have rotation : ∀ᶠ v in 𝓝[>] (0:ℝ), a+d v∈Ioo (-1:ℝ) 0 := by
    have lim := dl.const_add a
    rw [add_zero] at lim
    exact lim.eventually (isOpen_Ioo.mem_nhds ar)
  have lim : Tendsto (fun v => a+d v) (𝓝[>] (0:ℝ)) (𝓝 a) := by simpa only [add_zero] using dl.const_add a
  obtain ⟨v,⟨reference,kept⟩,interior,retained,vp⟩ := ((dl.eventually near).and (rotation.and ((lim.eventually keep).and self_mem_nhdsWithin))).exists
  have pos : 0<v := vp
  let b := a+d v
  have eq : tilt F (d v)=quadraticCore P η L b := by simp [F,b,quadraticCore,tilt,add_mul]; ring
  have last : 0<s*displacement (tilt F (d v)) H := by
    exact signed_reference (neg_one_pow_eq_or ℝ n) pos (reference 0).2
  have old (i : Fin n) : 0<(-1:ℝ)^i.val*displacement (tilt F (d v)) (h i) := by
    rcases mul_pos_iff.mp (signs i) with ⟨sw,up⟩|⟨sw,down⟩
    · exact mul_pos sw (pos_of_mul_pos_right (kept i).2 up.le)
    · exact mul_pos_of_neg_of_neg sw (neg_of_mul_pos_right (kept i).2 down.le)
  let all := Fin.snoc (α:=fun _ => ℝ) h H
  have inc : StrictMono all := strict_snoc (fun _ _ lt => mul_lt_mul_of_pos_left (ord lt) zp)
    (fun i => mul_lt_mul_of_pos_left (yt i) zp)
  have allPos (i : Fin (n+1)) : 0<all i := Fin.lastCases (by simpa only [all,Fin.snoc_last] using hp)
    (fun j => by simpa only [all,Fin.snoc_castSucc] using mul_pos zp (yp j)) i
  have marks (i : Fin (n+1)) : 0<(-1:ℝ)^i.val*displacement (tilt F (d v)) (all i) :=
    Fin.lastCases (by simpa only [all,Fin.snoc_last,Fin.val_last] using last)
      (fun j => by simpa only [all,Fin.snoc_castSucc,Fin.val_castSucc] using old j) i
  have W := Windows.of_samples (P:=tilt F (d v)) all inc
    (fun i x hx => eq ▸ flies b (Ioo_subset_Icc_self interior) x ((allPos i.castSucc).trans_le hx.1)) (by
      intro i
      have u := marks i.castSucc
      have w := marks i.succ
      rw [Fin.val_castSucc] at u
      rw [Fin.val_succ,pow_succ] at w
      have good := mul_pos u w
      have square : ((-1:ℝ)^i.val)^2=1 := by rw [← pow_mul,mul_comm i.val,pow_mul]; norm_num
      nlinarith only [good,congrArg (fun z => z*(displacement (tilt F (d v)) (all i.castSucc)*displacement (tilt F (d v)) (all i.succ))) square])
  exact ⟨b,interior,retained,⟨eq ▸ W⟩⟩

theorem core_windows_from_closed {P : ℝ[X]} {η L a T : ℝ} {n : ℕ} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) (ep : 0<η) (lp : 0<L)
    (ar : a∈Ioo (-1:ℝ) 0) (tp : 0<T) (Y : Fin n → ℝ) (yp : ∀ i, 0<Y i) (ord : StrictMono Y) (yt : ∀ i, Y i<T)
    (closed : displacement (quadraticCore P η L a) (verticalScale η L*T)=0)
    (signs : ∀ i, 0<(-1:ℝ)^i.val*displacement (quadraticCore P η L a) (verticalScale η L*Y i)) :
    ∃ b∈Ioo (-1:ℝ) 0, Nonempty (Windows (quadraticCore P η L b) n) := by
  obtain ⟨b,interior,_,windows⟩ := core_windows_retaining zero slope deg even top ep lp ar tp Y yp ord yt closed signs (fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨b,interior,windows⟩

theorem core_degree_brackets (t : ℕ) :
    ∃ P : ℝ[X], P.eval 0=0 ∧ P.natDegree=8+2*t ∧ Nonempty (Windows P (9+3*t)) := by
  obtain ⟨S⟩ := core_stages t
  obtain ⟨T,⟨ut,_,large⟩,tp⟩ := (S.physical_tests.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨L,⟨a,ar,closed,marks,_⟩,lp⟩ := (large.and (eventually_gt_atTop (0:ℝ))).exists
  have pd := S.degree
  have deg : 2<S.P.natDegree := by omega
  obtain ⟨b,_,brackets⟩ := core_windows_from_closed S.axis S.slope deg (pd ▸ even_two_mul _) S.leading
    S.parameter lp ar tp S.upper S.upperMarks.positive S.upperMarks.increasing ut closed marks
  exact ⟨_,by simp [core_eval,S.axis],(core_degree S.parameter lp b (by omega : 1<S.P.natDegree)).trans (by omega),brackets⟩

/-- In particular the degree-induction core alone yields a nonempty
open set of full exact-degree coefficients for every t before closure
by the exterior maximum. -/
theorem cycles_from_iterated_core (t : ℕ) {n : ℕ} (degree : 8+2*t≤n) : OpenCycles n (9+3*t) := by
  obtain ⟨P,zero,deg,⟨W⟩⟩ := core_degree_brackets t
  exact W.openCycles_of_degree_le zero (by omega) (by omega)

end ClassicalLienard

