module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.JoinedOrdinaryWindows
public import SparseLienard.ShiftedIncomingTests

@[expose] public section

/-! A finite list of strict physical ordinary signs persists on a closed
coefficient interval about a nonzero balance. Its endpoints bracket the
ordinary-limit difference. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff

def SignedOrdinaryHits (P : ℝ[X]) (h s : ℝ) : Prop :=
  ∃ l r : ℝ, Nonempty (HalfFlight (field P 1) (-1) h l) ∧ Nonempty (HalfFlight (field P 1) 1 h r) ∧ 0<s*(l-r)

def OrdinaryCoefficientBracket {ι : Type*} (F : ℝ → ℝ[X]) (lam : ℝ) (h sign : ι → ℝ) : Prop :=
  ∃ lo hi : ℝ, lo<lam ∧ lam<hi ∧ hi<0 ∧ ordinaryGap (F lo) 1<0 ∧ 0<ordinaryGap (F hi) 1 ∧
    ∀ a∈Icc lo hi, (F a).support=(F lam).support ∧ ∀ i, SignedOrdinaryHits (F a) (h i) (sign i)

theorem ordinary_coefficient_interval {ι : Type*} [Finite ι] (F : ℝ → ℝ[X]) {lam : ℝ}
    (negative : lam<0) (zero : ∀ a, (F a).eval 0=0)
    (smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (F z.1) 1) z.2))
    (mono : StrictMono (fun a => ordinaryGap (F a) 1)) (balance : ordinaryGap (F lam) 1=0)
    (support : ∀ a<0, (F a).support=(F lam).support)
    (h sign : ι → ℝ) (flights : ∀ a i, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      Nonempty (HalfFlight (field (F a) 1) σ (h i) (lowerHit (field (F a) 1) σ (h i))))
    (signed : ∀ i, 0<sign i*(lowerHit (field (F lam) 1) (-1) (h i)-lowerHit (field (F lam) 1) 1 (h i))) :
    OrdinaryCoefficientBracket F lam h sign := by
  let Xf := fun a => field (F a) 1
  have near (i) : ∀ᶠ a in 𝓝 lam, SignedOrdinaryHits (F a) (h i) (sign i) := by
    have cont (σ : ℝ) (side : σ=1 ∨ σ= -1) (sn : σ≠0) :
        ContinuousAt (fun a => lowerHit (Xf a) σ (h i)) lam := by
      let H := (flights lam i σ side).some
      exact continuous_lowerHit_parameter Xf smooth H sn (by simp [Xf,zero,H.upper_pos.ne'])
        (by simp [Xf,zero,H.lower_neg.ne])
    have gap := (cont (-1) (.inr rfl) (by norm_num)).sub (cont 1 (.inl rfl) one_ne_zero)
    filter_upwards [(gap.tendsto.const_mul (sign i)).eventually_const_lt (signed i)] with a good
    exact ⟨_,_,flights a i _ (.inr rfl),flights a i _ (.inl rfl),good⟩
  have all : ∀ᶠ a in 𝓝 lam, a<0 ∧ ∀ i, SignedOrdinaryHits (F a) (h i) (sign i) :=
    (gt_mem_nhds negative).and (eventually_all.mpr near)
  obtain ⟨δ,dp,inBall⟩ := Metric.mem_nhds_iff.mp all
  let lo := lam-δ/2
  let hi := lam+δ/2
  have l : lo<lam := sub_lt_self _ (half_pos dp)
  have u : lam<hi := lt_add_of_pos_right _ (half_pos dp)
  have good (a : ℝ) (ha : a∈Icc lo hi) : a<0 ∧ ∀ i, SignedOrdinaryHits (F a) (h i) (sign i) := by
    apply inBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rcases ha with ⟨low,high⟩
    dsimp only [lo,hi] at low high
    constructor <;> linarith
  refine ⟨lo,hi,l,u,(good _ (right_mem_Icc.mpr (l.trans u).le)).1,(mono l).trans_eq balance,
    balance.symm.trans_lt (mono u),fun a ha => ⟨support a (good a ha).1,(good a ha).2⟩⟩

/-- The polynomial and its two tails discharge the interval construction for
the diagonal Liénard preparation at an actual negative balance. -/
theorem PreparationProfile.ordinary_signed_interval {ι : Type*} [Finite ι] {E Q : ℝ[X]} {m : ℕ}
    (P : PreparationProfile E Q m) {T b lam : ℝ} (tp : 0<T) (bp : 0<b) (neg : lam<0)
    (balance : ordinaryLimit (preparedPolynomial E Q m T b lam) 1 1=ordinaryLimit (preparedPolynomial E Q m T b lam) 1 (-1))
    (h so : ι → ℝ) (hp : ∀ i, 0<h i) (hits : ∀ i, SignedOrdinaryHits (preparedPolynomial E Q m T b lam) (h i) (so i)) :
    OrdinaryCoefficientBracket (preparedPolynomial E Q m T b) lam h so := by
  let W := preparedPolynomial E Q m T b
  let P₀ := W 0
  have repr (a : ℝ) : W a=P₀+C a*X^m := by simp [W,P₀,preparedPolynomial]
  have all (a : ℝ) := prepared_all_flights P.seed_min P.even_low P.odd_low P.coefficient P.positive
    P.degree P.even_eval P.odd_eval tp b a
  obtain ⟨c,cp,K,_,tails⟩ := prepared_common_power_tail P.seed_min P.even_low P.odd_low P.coefficient
    P.positive P.degree P.even_eval P.odd_eval b
  let d : ℝ := ((2*m : ℕ) : ℝ)
  have hm := P.seed_min
  have mono := (odd_ordinary_gap_continuous_strictMono (P := P₀) (all 0).1 zero_lt_one cp
    (show 2<d by dsimp [d]; exact_mod_cast (show 2<2*m by omega)) hm
    (show (m:ℝ)<d by dsimp [d]; exact_mod_cast (show m<2*m by omega)) P.seed_odd
    (K := K) (by simpa only [P₀,W,d,Real.rpow_natCast,one_mul] using tails T tp 1 (.inl rfl))
    (by simpa only [P₀,W,d,Real.rpow_natCast,neg_one_mul] using tails T tp (-1) (.inr rfl))).2
  have absent : m∉E.support∪Q.support := by
    intro mem
    rcases Finset.mem_union.mp mem with he|hq
    · have := P.even_low _ he; omega
    · have := P.odd_low _ hq; omega
  have supp (a : ℝ) (an : a≠0) := preparedPolynomial_support (E := E) (Q := Q) tp.ne' bp.ne' an (disjoint_support_of_parity P.even_eval P.odd_eval) absent
  apply ordinary_coefficient_interval W neg (fun a => ((double_zero_iff _).mp (all a).1).1)
  · simpa only [repr] using affine_field_smooth P₀ (X^m) 1
  · simpa only [ordinaryGap,repr] using mono
  · exact sub_eq_zero.mpr balance
  · intro a negative; exact (supp a negative.ne).trans (supp lam neg.ne).symm
  · exact fun a i => (all a).2 (h i) (hp i)
  · intro i
    obtain ⟨_,_,⟨L⟩,⟨R⟩,sgn⟩ := hits i
    rwa [lowerHit_eq L,lowerHit_eq R]

theorem PreparationProfile.ordinary_interval {ι : Type*} [Finite ι] {E Q : ℝ[X]} {m : ℕ}
    (P : PreparationProfile E Q m) {T b lam : ℝ} (tp : 0<T) (bp : 0<b) (neg : lam<0)
    (balance : ordinaryLimit (preparedPolynomial E Q m T b lam) 1 1=ordinaryLimit (preparedPolynomial E Q m T b lam) 1 (-1))
    (h so si : ι → ℝ) (hp : ∀ i, 0<h i) (hits : ∀ i, SignedPositiveHits (preparedPolynomial E Q m T b lam) (h i) (so i) (si i)) :
    OrdinaryCoefficientBracket (preparedPolynomial E Q m T b) lam h so := by
  apply P.ordinary_signed_interval tp bp neg balance h so hp
  intro i
  obtain ⟨r,l,_,_,plus,minus,_,_,sgn,_⟩ := hits i
  exact ⟨l,r,minus,plus,sgn⟩

end SparseLienard
