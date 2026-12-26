module
public import Mathlib

@[expose] public section

/-! Lemma B.1. Integer grid brackets are checked against the actual
cubic equation. The action enclosure uses monotonicity of its integral
and the correct branch or landing on each reflected side. -/
noncomputable section
namespace ClassicalLienard.SplitCubic
open Set Filter Polynomial

def curve (a b x : ℝ) := x^3+a*x+b
def action (a x : ℝ) := (9/5)*x^5 + 2*a*x^3 + a^2*x

theorem action_deriv (a x : ℝ) : HasDerivAt (action a) ((3*x^2+a)^2) x := by
  unfold action
  convert! ((((hasDerivAt_pow 5 x).const_mul (9/5)).add ((hasDerivAt_pow 3 x).const_mul (2*a))).add
    ((hasDerivAt_id x).const_mul (a^2))) using 1
  simp
  ring

theorem action_integral (a x : ℝ) : (∫ r in (0:ℝ)..x, (3*r^2+a)^2) = action a x := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
    (fun r _ => action_deriv a r) (by apply Continuous.intervalIntegrable; fun_prop)
  simpa [action] using eq

theorem action_mono (a : ℝ) : Monotone (action a) :=
  monotone_of_deriv_nonneg (fun x => (action_deriv a x).differentiableAt)
    (fun x => (action_deriv a x).deriv ▸ sq_nonneg _)

def largest (a b y : ℝ) := sSup {x : ℝ | curve a b x = y}

def lowerFold (b k : ℝ) := b-2*k^3
def upperFold (b k : ℝ) := b+2*k^3

def incoming (a b k y : ℝ) := action a (largest a b y) -
  (if lowerFold b k < y then action a k - action a (-2*k) else 0)

def upper (a b k y : ℝ) := if lowerFold b k < y ∧ y < upperFold b k
  then action a (-2*k) else incoming a b k y

private theorem root_loc {a b k y l h : ℝ} (kp : 0 < k) (shape : a = -3*k^2)
    (outside : y < lowerFold b k ∨ upperFold b k < y)
    (ordered : l ≤ h) (cut : curve a b l < y ∧ y < curve a b h) :
    largest a b y ∈ Icc l h ∧ curve a b (largest a b y)=y ∧ 0<3*(largest a b y)^2+a := by
  have cont : Continuous (curve a b) := by unfold curve; fun_prop
  obtain ⟨v,loc,hit⟩ := intermediate_value_Icc ordered cont.continuousOn ⟨cut.1.le,cut.2.le⟩
  have separated (x : ℝ) (eq : curve a b x = y) :
      (y < lowerFold b k → x < -2*k) ∧ (upperFold b k < y → 2*k < x) := by
    have lo : (x-k)^2*(x+2*k) = y-lowerFold b k := by rw [← eq,shape]; unfold curve lowerFold; ring
    have hi : (x+k)^2*(x-2*k) = y-upperFold b k := by rw [← eq,shape]; unfold curve upperFold; ring
    constructor
    · intro below; by_contra! contrary
      nlinarith only [lo,below,mul_nonneg (sq_nonneg (x-k)) (by linarith : 0 ≤ x+2*k)]
    · intro above; by_contra! contrary
      nlinarith only [hi,above,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+k)) (sub_nonpos.mpr contrary)]
  have unique (x : ℝ) (eq : curve a b x = y) : x = v := by
    have fact : (x-v)*(x^2+x*v+v^2-3*k^2)=0 := by
      rw [← hit,shape] at eq
      unfold curve at eq
      linarith only [show (x-v)*(x^2+x*v+v^2-3*k^2) = x^3+(-3*k^2)*x-(v^3+(-3*k^2)*v) by ring,eq]
    have pos : 0 < x^2+x*v+v^2-3*k^2 := by
      rcases outside with below | above
      · have hx := (separated x eq).1 below
        have hv := (separated v hit).1 below
        nlinarith [mul_pos_of_neg_of_neg (by linarith : x < 0) (by linarith : v < 0),
          mul_pos_of_neg_of_neg (by linarith : x+2*k < 0) (by linarith : x-2*k < 0),sq_nonneg v]
      · have hx := (separated x eq).2 above
        have hv := (separated v hit).2 above
        nlinarith [mul_pos (by linarith : 0 < x) (by linarith : 0 < v),
          mul_pos (by linarith : 0 < x-2*k) (by linarith : 0 < x+2*k),sq_nonneg v]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right pos.ne')
  have set_eq : {x : ℝ | curve a b x = y} = {v} := Set.ext fun x =>
    ⟨fun h => unique x h, fun e => (show x=v from e) ▸ hit⟩
  have positive : 0<3*v^2+a := by
    rw [shape]
    rcases outside with below | above
    · have far := (separated v hit).1 below
      nlinarith only [mul_pos_of_neg_of_neg (by linarith : v+k<0) (by linarith : v-k<0)]
    · have far := (separated v hit).2 above
      nlinarith only [mul_pos (by linarith : 0<v+k) (by linarith : 0<v-k)]
  simpa [largest,set_eq] using And.intro loc (And.intro hit positive)

theorem root_outside_window {a b k y : ℝ} (kp : 0<k) (shape : a= -3*k^2)
    (outside : y<lowerFold b k ∨ upperFold b k<y) :
    curve a b (largest a b y)=y ∧ 0<3*(largest a b y)^2+a := by
  have grow (c : ℝ) : Tendsto (curve a c) Filter.atTop Filter.atTop := by
    let P : ℝ[X] := Polynomial.X^3+Polynomial.C a*Polynomial.X+Polynomial.C c
    have degree : P.natDegree=3 := by dsimp [P]; compute_degree!
    have hp : 0<P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [degree]; decide)
    have top : P.leadingCoeff=1 := by
      change P.coeff P.natDegree = 1
      rw [degree]
      simp [P,Polynomial.coeff_X_pow]
    change Tendsto (fun x : ℝ => x^3+a*x+c) atTop atTop
    simpa [P] using P.tendsto_atTop_of_leadingCoeff_nonneg hp (top ▸ zero_le_one)
  obtain ⟨R,rp,hi,lo⟩ := ((Filter.eventually_gt_atTop (0:ℝ)).and
    (((grow b).eventually_gt_atTop y).and ((grow (-b)).eventually_gt_atTop (-y)))).exists
  have neg : curve a b (-R)= -curve a (-b) R := by unfold curve; ring
  exact (root_loc kp shape outside (by linarith : -R≤R) ⟨by rw [neg]; linarith,hi⟩).2

inductive Branch | below | landing | above deriving DecidableEq, Repr
open Branch

structure Sample where
  branch : Branch
  grid : ℤ

def lowX (s : Sample) : ℝ := s.grid / 100000
def highX (s : Sample) : ℝ := ((s.grid:ℝ)+1) / 100000

/-- Bounds use rational outward replacements for the fold parameter. -/
def lowerAction (s : Sample) (a _kl kh : ℝ) := match s.branch with
  | below => action a (lowX s)
  | landing => -138/5*kh^5
  | above => action a (lowX s) - 162/5*kh^5

def upperAction (s : Sample) (a kl _kh : ℝ) := match s.branch with
  | below => action a (highX s)
  | landing => -138/5*kl^5
  | above => action a (highX s) - 162/5*kl^5

def Valid (s : Sample) (a b kl kh y : ℝ) := match s.branch with
  | below => y < lowerFold b kh ∧ curve a b (lowX s) < y ∧ y < curve a b (highX s)
  | landing => lowerFold b kl < y ∧ y < upperFold b kl
  | above => upperFold b kh < y ∧ curve a b (lowX s) < y ∧ y < curve a b (highX s)

theorem valid_encloses {a b kl kh k y : ℝ} (s : Sample) (klp : 0 < kl) (lb : kl ≤ k)
    (ub : k ≤ kh) (shape : a = -3*k^2) (valid : Valid s a b kl kh y) :
    upper a b k y ∈ Icc (lowerAction s a kl kh) (upperAction s a kl kh) ∧
    y ≠ lowerFold b k ∧ y ≠ upperFold b k ∧
    (s.branch ≠ landing → incoming a b k y = upper a b k y) := by
  have kp := klp.trans_le lb
  have low3 := pow_le_pow_left₀ klp.le lb 3
  have high3 := pow_le_pow_left₀ kp.le ub 3
  have low5 := pow_le_pow_left₀ klp.le lb 5
  have high5 := pow_le_pow_left₀ kp.le ub 5
  have height : lowerFold b k < upperFold b k := by unfold lowerFold upperFold; linarith [pow_pos kp 3]
  have correction : action a k - action a (-2*k) = 162/5*k^5 := by rw [shape]; unfold action; ring
  have atLanding : action a (-2*k) = -138/5*k^5 := by rw [shape]; unfold action; ring
  have grid_order : lowX s ≤ highX s := by unfold lowX highX; linarith
  cases kind : s.branch with
  | below =>
    simp only [Valid, kind] at valid
    have low : y < lowerFold b k := by unfold lowerFold at *; linarith [valid.1]
    have loc := (root_loc kp shape (.inl low) grid_order valid.2).1
    have skip : ¬ lowerFold b k < y := low.not_gt
    simp only [upper,skip,false_and,ite_false,incoming,sub_zero,lowerAction,upperAction,kind]
    exact ⟨⟨action_mono a loc.1,action_mono a loc.2⟩,low.ne,(low.trans height).ne,fun _ => trivial⟩
  | landing =>
    simp only [Valid, kind] at valid
    have inWindow : lowerFold b k < y ∧ y < upperFold b k := by
      unfold lowerFold upperFold at *
      constructor <;> linarith [valid.1,valid.2]
    simp only [upper, inWindow, and_self, ite_true, atLanding, lowerAction, upperAction, kind]
    exact ⟨⟨by linarith,by linarith⟩,inWindow.1.ne',inWindow.2.ne,fun h => (h rfl).elim⟩
  | above =>
    simp only [Valid, kind] at valid
    have high : upperFold b k < y := by unfold upperFold at *; linarith [valid.1]
    have loc := (root_loc kp shape (.inr high) grid_order valid.2).1
    have aboveMin := height.trans high
    simp only [upper, high.not_gt, and_false, ite_false, incoming, aboveMin, ite_true, correction,
      lowerAction, upperAction, kind]
    exact ⟨⟨by linarith [action_mono a loc.1],by linarith [action_mono a loc.2]⟩,
      aboveMin.ne',high.ne',fun _ => trivial⟩

structure Row where
  y : ℚ
  plus : Sample
  minus : Sample
  low : ℚ
  high : ℚ

def table : Fin 8 → Row := ![
  ⟨-12, ⟨below,-179633⟩, ⟨below,-308086⟩, 81,82⟩,
  ⟨-762/100, ⟨landing,0⟩, ⟨below,-289690⟩, -85/100,-82/100⟩,
  ⟨-761/100, ⟨above,115639⟩, ⟨below,-289645⟩, 40/100,44/100⟩,
  ⟨0, ⟨above,216631⟩, ⟨below,-249204⟩, -79,-77⟩,
  ⟨999/100, ⟨above,274737⟩, ⟨landing,0⟩, 21,23⟩,
  ⟨1001/100, ⟨above,274829⟩, ⟨above,200111⟩, -43/100,-40/100⟩,
  ⟨100, ⟨above,483219⟩, ⟨above,473570⟩, 610,615⟩,
  ⟨100000, ⟨above,4642430⟩, ⟨above,4643619⟩, -98000,-96000⟩]

private def kl : ℝ := 57735/100000
private def kh : ℝ := 57736/100000
def kPlus := Real.sqrt (1/3)

private theorem row_checks (i : Fin 8) :
    let r := table i
    Valid r.plus (-1) (-8) kl kh r.y ∧ Valid r.minus (-3) 8 1 1 r.y ∧
    (r.low:ℝ) < lowerAction r.plus (-1) kl kh - upperAction r.minus (-3) 1 1 - 493/2 ∧
    upperAction r.plus (-1) kl kh - lowerAction r.minus (-3) 1 1 - 493/2 < (r.high:ℝ) := by
  fin_cases i <;> norm_num [table,Valid,curve,action,lowerFold,upperFold,lowX,highX,lowerAction,upperAction,kl,kh]

def upperDiff (y : ℝ) := upper (-1) (-8) kPlus y - upper (-3) 8 1 y - 493/2
def incomingDiff (y : ℝ) := incoming (-1) (-8) kPlus y - incoming (-3) 8 1 y - 493/2

theorem certified_rows (i : Fin 8) :
    let r := table i
    upperDiff r.y ∈ Ioo (r.low:ℝ) (r.high:ℝ) ∧
      (r.y:ℝ) ≠ lowerFold (-8) kPlus ∧ (r.y:ℝ) ≠ upperFold (-8) kPlus ∧
      (r.y:ℝ) ≠ lowerFold 8 1 ∧ (r.y:ℝ) ≠ upperFold 8 1 ∧
      ((i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 7) → incomingDiff r.y = upperDiff r.y) := by
  let r := table i
  obtain ⟨p,m,l,h⟩ := row_checks i
  have sq : kPlus^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have nn : 0 ≤ kPlus := Real.sqrt_nonneg _
  have lo : kl ≤ kPlus := by unfold kl; nlinarith
  have hi : kPlus ≤ kh := by unfold kh; nlinarith
  obtain ⟨pc,pmin,pmax,pi⟩ := valid_encloses r.plus (by norm_num [kl]) lo hi (by linarith : (-1:ℝ) = -3*kPlus^2) p
  obtain ⟨mc,mmin,mmax,mi⟩ := valid_encloses r.minus (by norm_num : (0:ℝ)<1) le_rfl le_rfl (by norm_num : (-3:ℝ) = -3*1^2) m
  refine ⟨⟨?_,?_⟩,pmin,pmax,mmin,mmax,?_⟩
  · apply l.trans_le
    exact sub_le_sub_right (sub_le_sub pc.1 mc.2) _
  · apply lt_of_le_of_lt _ h
    exact sub_le_sub_right (sub_le_sub pc.2 mc.1) _
  · intro indices
    have outside : r.plus.branch ≠ landing ∧ r.minus.branch ≠ landing := by
      rcases indices with e | e | e | e <;> subst i <;> decide +kernel
    unfold incomingDiff upperDiff
    rw [pi outside.1, mi outside.2]

theorem signed_rows (i : Fin 8) : 0 < (-1:ℝ)^i.val * upperDiff (table i).y := by
  have loc := (certified_rows i).1
  change (↑(table i).low:ℝ) < upperDiff (table i).y ∧ upperDiff (table i).y < (↑(table i).high:ℝ) at loc
  fin_cases i <;> norm_num [table] at * <;> linarith

end ClassicalLienard.SplitCubic
