module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TurnResponse
public import SparseLienard.OutwardAction

public section

/-! The derivative of the difference of the two squared lower hits at
one upper launch, and its reverse-section analogue at one lower hit. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

/-- One physical lower-hit square differentiated in the launch. -/
theorem HalfFlight.squared_lower_derivative {P : ℝ[X]} {ε σ h b : ℝ}
    (F : HalfFlight (field P ε) σ h b) (nz : σ≠0) (zero : P.eval 0=0) :
    HasDerivAt (fun v => (lowerHit (field P ε) σ v)^2/2)
      (h*Real.exp (∫ t in (0:ℝ)..F.time,-σ*P.derivative.eval (F.path t 0))) h := by
  convert! ((F.lower_derivative nz zero).pow 2).div_const 2 using 1
  rw [lowerHit_eq F]
  field_simp [F.lower_neg.ne]
  ring

/-- The launch varies with the positive turn's potential. Both lower
hits are evaluated at that same launch. The exponential costs are actual
time integrals on the indicated half-flights. -/
theorem paired_turn_derivative {P : ℝ[X]} {ε h b c t : ℝ}
    (F : HalfFlight (field P ε) 1 h b) (G : HalfFlight (field P ε) (-1) h c)
    (ep : 0<ε) (zero : P.eval 0=0) (inside : t∈Ioo 0 F.time)
    (turn : F.path t 1=P.eval (F.path t 0)) :
    let T := turnPotential P ε 1 h
    let plus := fun v => -(1:ℝ)*P.derivative.eval (F.path v 0)
    let minus := fun v => -(-1:ℝ)*P.derivative.eval (G.path v 0)
    ∃ launch : ℝ → ℝ, launch T=h ∧
      (∀ᶠ u in 𝓝 T, turnPotential P ε 1 (launch u)=u ∧
        ∀ σ∈({(1:ℝ),-1}:Set ℝ), Nonempty (HalfFlight (field P ε) σ (launch u) (lowerHit (field P ε) σ (launch u)))) ∧
      HasDerivAt (fun u => ((lowerHit (field P ε) 1 (launch u))^2-(lowerHit (field P ε) (-1) (launch u))^2)/2)
        (ε*(Real.exp (∫ v in t..F.time,plus v)-Real.exp ((∫ v in (0:ℝ)..G.time,minus v)-(∫ v in (0:ℝ)..t,plus v)))) T := by
  dsimp only
  let T := turnPotential P ε 1 h
  let J := ∫ v in (0:ℝ)..t, -(1:ℝ)*P.derivative.eval (F.path v 0)
  let K := ∫ v in (0:ℝ)..G.time, -(-1:ℝ)*P.derivative.eval (G.path v 0)
  obtain ⟨β,base,reg,near,upper,lower⟩ := F.squared_hits_in_turn ep one_ne_zero zero inside turn
  have βd := (reg.differentiableAt (by simp)).hasDerivAt
  have square := ((βd.pow 2).div_const 2).unique upper
  have identity : deriv β T=ε*Real.exp (-J)/h := by
    simp only [base,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] at square
    apply (eq_div_iff F.upper_pos.ne').mpr
    change 2*h*deriv β T/2=ε*Real.exp (-J) at square
    linarith only [square]
  obtain ⟨τ,_,_,_,nearG⟩ := actual_half_germ zero (by norm_num : (-1:ℝ)≠0) G
  have left := (reg.continuousAt.tendsto).eventually (base ▸ nearG)
  refine ⟨β,base,?_,?_⟩
  · filter_upwards [near,left] with u pos neg
    refine ⟨pos.1,?_⟩
    intro σ side
    rcases (show σ=1 ∨ σ= -1 by simpa using side) with rfl|rfl
    · exact pos.2
    · exact ⟨neg.choose⟩
  · have ld : HasDerivAt (fun v => (lowerHit (field P ε) (-1) v)^2/2) (h*Real.exp K) (β T) :=
      by rw [show β T=h from base]; exact G.squared_lower_derivative (by norm_num) zero
    have d := lower.sub (ld.comp T βd)
    have diff : (fun u => ((lowerHit (field P ε) 1 (β u))^2-(lowerHit (field P ε) (-1) (β u))^2)/2)=
        (fun u => (lowerHit (field P ε) 1 (β u))^2/2)-
          ((fun v => (lowerHit (field P ε) (-1) v)^2/2) ∘ β) := by funext u; simp [sub_div]
    rw [diff]
    convert! d using 1
    change ε*(_-Real.exp (K-J))=ε*_-h*Real.exp K*deriv β T
    rw [identity,Real.exp_sub,Real.exp_neg]
    field_simp [F.upper_pos.ne',Real.exp_ne_zero]

/-- Vary the magnitude of a common negative lower hit. The squared upper
difference is differentiated on the reflected sections. Its derivative
uses the positive-sign action integrals in original physical time. -/
theorem shared_lower_upper_derivative {P : ℝ[X]} {ε v x y : ℝ}
    (F : HalfFlight (field P ε) 1 x (-v)) (G : HalfFlight (field P ε) (-1) y (-v))
    (zero : P.eval 0=0) :
    HasDerivAt (fun h => ((lowerHit (field (-P) ε) 1 h)^2-(lowerHit (field (-P) ε) (-1) h)^2)/2)
      (v*(Real.exp (∫ t in (0:ℝ)..F.time, (1:ℝ)*P.derivative.eval (F.path t 0))-
        Real.exp (∫ t in (0:ℝ)..G.time, (-1:ℝ)*P.derivative.eval (G.path t 0)))) v := by
  have side {σ u : ℝ} (J : HalfFlight (field P ε) σ u (-v)) (nz : σ≠0) :
      HasDerivAt (fun h => (lowerHit (field (-P) ε) σ h)^2/2)
        (v*Real.exp (∫ t in (0:ℝ)..J.time,σ*P.derivative.eval (J.path t 0))) v := by
    obtain ⟨A,time,path⟩ := J.exists_flip
    have d := A.squared_lower_derivative nz (by simp [zero])
    have rev := intervalIntegral.integral_comp_sub_left (fun t => σ*P.derivative.eval (J.path t 0))
      (a := (0:ℝ)) (b := J.time) J.time
    have integral : (∫ t in (0:ℝ)..A.time, -σ*(-P).derivative.eval (A.path t 0))=
        ∫ t in (0:ℝ)..J.time, σ*P.derivative.eval (J.path t 0) := by
      simp only [time,path,Polynomial.derivative_neg,Polynomial.eval_neg,neg_mul_neg]
      simpa only [sub_zero,sub_self] using rev
    simpa only [neg_neg,integral] using d
  have d := (side F one_ne_zero).sub (side G (by norm_num))
  simp only [sub_div,mul_sub]
  exact d

/-- At a common upper and lower hit, nonzero derivative on the reverse
section is equivalent to unequal derivatives of the original two
half-return germs. -/
theorem shared_lower_simple_iff {P : ℝ[X]} {ε v h : ℝ}
    (F : HalfFlight (field P ε) 1 h (-v)) (G : HalfFlight (field P ε) (-1) h (-v))
    (zero : P.eval 0=0) :
    deriv (fun w => ((lowerHit (field (-P) ε) 1 w)^2-(lowerHit (field (-P) ε) (-1) w)^2)/2) v ≠ 0 ↔
      deriv (lowerHit (field P ε) 1) h ≠ deriv (lowerHit (field P ε) (-1)) h := by
  have vn : v≠0 := fun eq => F.lower_neg.ne (by rw [eq,neg_zero])
  have coeff : h/(-v)≠0 := div_ne_zero F.upper_pos.ne' (neg_ne_zero.mpr vn)
  have derivative (σ : ℝ) (J : HalfFlight (field P ε) σ h (-v)) (nz : σ≠0) :
      deriv (lowerHit (field P ε) σ) h=(h/(-v))*Real.exp (-(∫ t in (0:ℝ)..J.time,σ*P.derivative.eval (J.path t 0))) := by
    simpa only [neg_mul,intervalIntegral.integral_neg] using (J.lower_derivative nz zero).deriv
  rw [(shared_lower_upper_derivative F G zero).deriv,derivative 1 F one_ne_zero,derivative (-1) G (by norm_num)]
  simp [vn,coeff,sub_eq_zero,Real.exp_injective.eq_iff]
  exact not_congr (by constructor <;> intro eq <;> linarith only [eq])

theorem hyperbolic_of_shared_lower_derivative {P : ℝ[X]} {ε v h : ℝ}
    (F : HalfFlight (field P ε) 1 h (-v)) (G : HalfFlight (field P ε) (-1) h (-v))
    (zero : P.eval 0=0)
    (simple : deriv (fun w => ((lowerHit (field (-P) ε) 1 w)^2-(lowerHit (field (-P) ε) (-1) w)^2)/2) v≠0) :
    ∃ O : Set Hilbert16Target.Plane, Hilbert16Target.HyperbolicLimitCycle (field P ε) O ∧ O∩upperAxis={axis h} := by
  obtain ⟨γ,_,_,mark,_,orbit⟩ := multiplier_of_actual_halves zero F G
  exact ⟨range γ,orbit ((shared_lower_simple_iff F G zero).mp simple),mark⟩

end SparseLienard
