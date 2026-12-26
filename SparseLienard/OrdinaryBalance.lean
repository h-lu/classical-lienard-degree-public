module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TailCoefficient

@[expose] public section

/-! Existence on the entire odd-coefficient line. At a fixed sampled
radius the ordinary limit is at most the profile value. On the opposite
side strict coefficient comparison supplies a fixed lower bound. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter Set
open scoped Topology

theorem ordinaryLimit_le_profile {P : ℝ[X]} {ε σ c d K : ℝ} (divisible : X^2∣P) (he : 0<ε)
    (unit : σ*σ=1) (cp : 0<c) (dp : 2<d) (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) {r : ℝ} (rp : 0≤r) :
    ordinaryLimit P ε σ≤P.eval (σ*r) := by
  let F := polynomialIncomingFamily divisible he unit cp dp tail
  apply le_of_tendsto (F.intercept_atTop divisible he unit cp dp tail)
  apply Eventually.of_forall
  intro h
  have Y := (F.solves h).graph
  exact ((Y.mono (Icc_subset_Ici_self : Icc 0 r ⊆ Ici 0)).monotoneOn he.le le_rfl
    (left_mem_Icc.mpr rp) (right_mem_Icc.mpr rp) rp).trans (Y.below r rp).le

def ordinaryGap (P : ℝ[X]) (ε : ℝ) := ordinaryLimit P ε 1-ordinaryLimit P ε (-1)
def balanceCoefficient (P : ℝ[X]) (ε : ℝ) (m : ℕ) :=
  sInf {a : ℝ | ordinaryGap (P+C a*X^m) ε=0}

theorem unique_ordinary_balance {P : ℝ[X]} {ε c d K : ℝ} {m : ℕ}
    (divisible : X^2∣P) (he : 0<ε) (cp : 0<c) (dp : 2<d) (hm : 2 ≤ m) (sub : (m:ℝ)<d) (odd : Odd m)
    (right : ∀ x≥K, c*x^d≤P.eval x) (left : ∀ x≥K, c*x^d≤P.eval (-x)) :
    let gap := fun a => ordinaryGap (P+C a*X^m) ε
    Continuous gap ∧ StrictMono gap ∧ gap (balanceCoefficient P ε m)=0 ∧
      (∀ a, gap a=0 ↔ a=balanceCoefficient P ε m) ∧
      ∃ l u : ℝ, l<balanceCoefficient P ε m ∧ balanceCoefficient P ε m<u ∧ gap l<0 ∧ 0<gap u := by
  let gap := fun a => ordinaryGap (P+C a*X^m) ε
  obtain ⟨cont,mono⟩ := odd_ordinary_gap_continuous_strictMono divisible he cp dp hm sub odd right left
  have r : ∀ x≥K, c*x^d≤P.eval (1*x) := by simpa
  have l : ∀ x≥K, c*x^d≤P.eval ((-1)*x) := by simpa
  have sample (a σ : ℝ) (unit : σ*σ=1) (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) :
      ordinaryLimit (P+C a*X^m) ε σ≤P.eval σ+a*σ^m := by
    obtain ⟨M,uniform⟩ := power_tail_add_monomial unit cp sub tail |a|
    simpa using ordinaryLimit_le_profile (add_monomial_double_zero divisible hm a) he unit (half_pos cp) dp
      (fun x hx => uniform x hx a le_rfl) (r := 1) zero_le_one
  let u := max 0 (P.eval (-1)-ordinaryLimit P ε 1)+1
  let v := min 0 (ordinaryLimit P ε (-1)-P.eval 1)-1
  have up : 0<u := by dsimp [u]; linarith [le_max_left 0 (P.eval (-1)-ordinaryLimit P ε 1)]
  have vn : v<0 := by dsimp [v]; linarith [min_le_left 0 (ordinaryLimit P ε (-1)-P.eval 1)]
  have pos : 0<gap u := by
    have lo := ordinaryLimit_add_monomial_lt (a := 0) (b := u) divisible he (by norm_num : (1:ℝ)*1=1) cp dp hm sub r (by simpa)
    simp only [map_zero,zero_mul,add_zero] at lo
    have hi := sample u (-1) (by norm_num) l
    rw [odd.neg_one_pow,mul_neg_one] at hi
    apply sub_pos.mpr
    apply lt_trans _ lo
    dsimp [u] at hi
    linarith only [hi,le_max_right 0 (P.eval (-1)-ordinaryLimit P ε 1)]
  have neg : gap v<0 := by
    have lo := ordinaryLimit_add_monomial_lt (a := 0) (b := v) divisible he (by norm_num : (-1:ℝ)*(-1)=1) cp dp hm sub l
      (by simpa [odd.neg_one_pow])
    simp only [map_zero,zero_mul,add_zero] at lo
    have hi := sample v 1 (by norm_num) r
    rw [one_pow,mul_one] at hi
    apply sub_neg.mpr
    apply lt_trans _ lo
    dsimp [v] at hi
    linarith only [hi,min_le_right 0 (ordinaryLimit P ε (-1)-P.eval 1)]
  obtain ⟨a,loc,zero⟩ := intermediate_value_Ioo (vn.trans up).le cont.continuousOn (show 0∈Ioo (gap v) (gap u) from ⟨neg,pos⟩)
  have unique (t : ℝ) : gap t=0 ↔ t=a := ⟨fun t0 => mono.injective (t0.trans zero.symm),fun eq => eq ▸ zero⟩
  have setEq : {t | gap t=0}={a} := Set.ext fun t => unique t
  have id : balanceCoefficient P ε m=a := by change sInf {t | gap t=0}=_; rw [setEq,csInf_singleton]
  dsimp only
  rw [id]
  exact ⟨cont,mono,zero,unique,v,u,loc.1,loc.2,neg,pos⟩

/-- Pointwise convergence at fixed coefficient probes implies convergence
of the exact balances. No uniform-in-coefficient convergence is needed. -/
theorem balance_limit_of_probes {ι : Type*} {l : Filter ι} {g : ℝ → ℝ} {G : ι → ℝ → ℝ} {a : ℝ} {b : ι → ℝ}
    (inc : StrictMono g) (zero : g a=0) (mono : ∀ᶠ i in l, StrictMono (G i))
    (roots : ∀ᶠ i in l, G i (b i)=0) (probes : ∀ x, Tendsto (fun i => G i x) l (𝓝 (g x))) : Tendsto b l (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro x xa
    have neg := (inc xa).trans_eq zero
    filter_upwards [(probes x).eventually_lt_const neg,mono,roots] with i less order root
    exact order.lt_iff_lt.mp (less.trans_eq root.symm)
  · intro x ax
    have pos := zero ▸ inc ax
    filter_upwards [(probes x).eventually_const_lt pos,mono,roots] with i less order root
    exact order.lt_iff_lt.mp (root.trans_lt less)

end SparseLienard
