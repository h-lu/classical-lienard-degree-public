module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedCrossing
public import SparseLienard.PhysicalGapOrder

public section

/-! Uniform transfer from a directional derivative of the capped or prefix
action to the lower hits of actual ordinary flights and incoming rays. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem exists_above_height_cut {E Q R : ℝ[X]} (lp : 0<E.leadingCoeff) (dp : 0<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree) (h r : ℝ) :
    ∃ A≥r, AboveHeightCut E Q R h A := by
  have bound := perturbed_power_tail lp dp dq dr
  have tall := ((tendsto_pow_atTop (α := ℝ) dp.ne').const_mul_atTop (div_pos lp (by norm_num : (0:ℝ)<4))).eventually (eventually_gt_atTop h)
  obtain ⟨A,all⟩ := ((eventually_ge_atTop r).and ((eventually_ge_atTop (1:ℝ)).and (tall.and bound))).exists_forall_of_atTop
  exact ⟨A,(all A le_rfl).1,(all A le_rfl).2.1,fun z z1 z2 x hx => (all x hx).2.2.1.trans_le ((all x hx).2.2.2 z z1 z2)⟩

theorem physical_ordinary_sign_of_variation {E Q g : ℝ[X]} {m : ℕ} {h sign b B value minCut : ℝ}
    (W : FirstCrossingWindow E h) (base : ∀ x, E.derivative.eval x=x*g.eval x)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree) (e2 : X^2∣E) (q2 : X^2∣Q)
    (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r)
    (hp : 0<h) (signed : 0<sign*value) (bp : 0<b) (bn : 0≤B)
    (variation : ∀ (k w : ℝ[X]) (A : ℝ), AboveHeightCut E Q (X^m) h A → minCut≤A → W.right≤A →
      (∀ x, Q.derivative.eval x=x*k.eval x) → ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 →
      HasDerivAt (fun t => inwardWeightedAction (profileCap E Q (X^m) (t,s t) h A)
        (perturbedPolynomial g k w (t,s t)) W.right) value 0) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial E Q m T b lam
      ∃ yp ym : ℝ, Nonempty (HalfFlight (field P 1) 1 (T^(2*m)*h) yp) ∧
        Nonempty (HalfFlight (field P 1) (-1) (T^(2*m)*h) ym) ∧
        0<sign*((ym-ordinaryLimit P 1 (-1))-(yp-ordinaryLimit P 1 1)) := by
  let R : ℝ[X] := X^m
  have dr : R.natDegree<E.natDegree := by simpa [R] using md
  obtain ⟨A,large,cut⟩ := exists_above_height_cut lp (by omega) dq dr h (max minCut W.right)
  obtain ⟨k,dk⟩ := exists_radial_slope q2 1
  obtain ⟨w,dw⟩ := exists_radial_slope (P := R) (pow_dvd_pow X hm) 1
  simp only [one_mul] at dk dw
  have dA := (le_max_right minCut W.right).trans large
  obtain ⟨C,_,rates⟩ := prepared_ordinary_prefix_rate (b := b) (B := B) W hp hm odd lp dp dq md e2 q2 ee oq
    (fun x => (base x).symm) dk dw cut dA
  let F := fun z : ℝ × ℝ => inwardWeightedAction (profileCap E Q R z h A) (perturbedPolynomial g k w z) W.right
  have margin := prepared_action_margin (F := F) (C := C) hm signed bp bn
    (variation k w A cut ((le_max_left minCut W.right).trans large) dA (fun x => (dk x).symm))
  filter_upwards [rates,margin,eventually_gt_atTop (0:ℝ)] with T real comparison tp
  intro lam l
  let P := preparedPolynomial E Q m T b lam
  let V := T^(2*m)
  let t := b/T
  let u := lam/T^m
  have vp : 0<V := pow_pos tp _
  obtain ⟨yp,Y,lowerP,bndP⟩ := real lam l 1 (.inl rfl)
  obtain ⟨ym,M,lowerM,bndM⟩ := real lam l (-1) (.inr rfl)
  let x := (yp-ordinaryLimit P 1 1)/V
  let y := (ym-ordinaryLimit P 1 (-1))/V
  have plus : |-(T/V)^2*Real.log x-F (t,u)|≤C/T^2 := by simpa only [one_mul] using bndP
  have minus : |-(T/V)^2*Real.log y-F (-t,-u)|≤C/T^2 := by simpa only [neg_one_mul] using bndM
  have order := gap_order_of_action_margin (div_pos (sub_pos.mpr lowerP) vp) (div_pos (sub_pos.mpr lowerM) vp)
    (sq_pos_of_pos (div_pos tp vp)) plus minus (comparison lam l)
  refine ⟨yp,ym,Y,M,?_⟩
  have eq : sign*((ym-ordinaryLimit P 1 (-1))-(yp-ordinaryLimit P 1 1))=V*(sign*(y-x)) := by
    dsimp only [x,y]; field_simp [show V≠0 from vp.ne']
  rw [eq]; exact mul_pos vp order

theorem physical_incoming_sign_of_variation {E Q g : ℝ[X]} {m : ℕ} {h sign b B value : ℝ}
    (base : ∀ x, E.derivative.eval x=x*g.eval x)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0 < E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree)
    (e2 : X^2∣E) (q2 : X^2∣Q) (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r)
    (hp : 0<h) (positive : 0<sign*value) (bp : 0<b) (bn : 0≤B)
    (variation : ∀ (k w : ℝ[X]) (A : ℝ), AboveHeightCut E Q (X^m) h A →
      (∀ x, Q.derivative.eval x=x*k.eval x) → ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 →
      HasDerivAt (fun t => cappedInwardAction (perturbedProfile E Q (X^m) (t,s t))
        (perturbedPolynomial g k w (t,s t)) h A) value 0) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial E Q m T b lam
      ∃ yp ym : ℝ, PhysicalIncomingMark P 1 (T^(2*m)*h) yp ∧ PhysicalIncomingMark P (-1) (T^(2*m)*h) ym ∧
        0<sign*((yp-ordinaryLimit P 1 1)-(ym-ordinaryLimit P 1 (-1))) := by
  obtain ⟨g',k,w,dg,dk,_,A,_,cut,C,cp,rates⟩ := prepared_positive_incoming_rate (b := b) (B := B)
    hp.le hm odd lp dp dq md e2 q2 ee oq
  obtain rfl : g'=g := radial_weight_unique (fun x => (dg x).trans (base x))
  let F := fun z : ℝ × ℝ => cappedInwardAction (perturbedProfile E Q (X^m) z) (perturbedPolynomial g' k w z) h A
  have margin := prepared_action_margin (F := F) (C := C) hm positive bp bn
    (variation k w A cut (fun x => (dk x).symm))
  filter_upwards [rates,margin,eventually_gt_atTop (0:ℝ)] with T real comparison tp
  have Vp : 0<T^(2*m) := pow_pos tp _
  intro lam l
  let t := b/T
  let u := lam/T^m
  let P := preparedPolynomial E Q m T b lam
  let V := T^(2*m)
  obtain ⟨yp,Y,lowerP,bndP⟩ := real lam l 1 (.inl rfl) h ⟨hp.le,le_rfl⟩
  obtain ⟨ym,M,lowerM,bndM⟩ := real lam l (-1) (.inr rfl) h ⟨hp.le,le_rfl⟩
  let x := (ordinaryLimit P 1 1-yp)/V
  let y := (ordinaryLimit P 1 (-1)-ym)/V
  have p : |-(T/V)^2*Real.log x-F (t,u)|≤C/T^2 := by simpa only [one_mul] using bndP
  have n : |-(T/V)^2*Real.log y-F (-t,-u)|≤C/T^2 := by simpa only [neg_one_mul] using bndM
  have result := gap_order_of_action_margin (div_pos (sub_pos.mpr lowerP) Vp) (div_pos (sub_pos.mpr lowerM) Vp)
    (sq_pos_of_pos (div_pos tp Vp)) p n (comparison lam l)
  refine ⟨yp,ym,Y,M,?_⟩
  have eq : sign*((yp-ordinaryLimit P 1 1)-(ym-ordinaryLimit P 1 (-1)))=V*(sign*(y-x)) := by
    dsimp only [x,y]; field_simp [show V≠0 from Vp.ne']; ring
  rw [eq]; exact mul_pos Vp result

end SparseLienard
