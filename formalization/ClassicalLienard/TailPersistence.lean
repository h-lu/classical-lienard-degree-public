import ClassicalLienard.MonomialTests

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Lemma 3.2(ii) on one common parameter set. For a new even power
take both coefficients equal and positive. For an odd power below m,
take opposite signed coefficients. Each old positive level remains
disjoint from the entire positive critical set on both sides. -/
theorem finite_power_persistence {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {t u : ι → ℝ}
    {P M : ℝ[X]} {m k n j : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (kp : 0<k) (cp : 0<P.leadingCoeff) (cm : 0<M.leadingCoeff)
    (pz : P.eval 0=0) (mz : M.eval 0=0) (pf : ∀ x≥0, 0≤P.eval x) (mf : ∀ x≥0, 0≤M.eval x)
    (tl : Tendsto t l (𝓝 0)) (ul : Tendsto u l (𝓝 0)) (tk : ∀ᶠ i in l, 0≤t i ∨ k ≤ m) (uk : ∀ᶠ i in l, 0≤u i ∨ k ≤ m)
    (Y sign : Fin n → ℝ) (incoming : Fin n → Bool) (yp : ∀ i, 0<Y i)
    (regular : ∀ i, RegularLevel P (Y i) ∧ RegularLevel M (Y i)) (strict : ∀ i, 0<sign i*
      (if incoming i then incomingCost M M.derivative.divX (Y i)-incomingCost P P.derivative.divX (Y i)
       else upperCostAt P P.derivative.divX (Y i)-upperCostAt M M.derivative.divX (Y i)))
    (w s : Fin j → ℝ) (wp : ∀ i, 0<w i) (negative : ∀ i, 0<s i*(radialMass P.eval (-w i)-radialMass M.eval (-w i))) :
    ∀ᶠ b in l, let A := addPower P k (t b)
      let B := addPower M k (u b)
      (∀ i, RegularLevel A (Y i) ∧ RegularLevel B (Y i) ∧ 0<sign i*
        (if incoming i then incomingCost B B.derivative.divX (Y i)-incomingCost A A.derivative.divX (Y i)
         else upperCostAt A A.derivative.divX (Y i)-upperCostAt B B.derivative.divX (Y i))) ∧
      ∀ i, 0<s i*(radialMass A.eval (-w i)-radialMass B.eval (-w i)) := by
  dsimp only
  apply Filter.Eventually.and
  · apply eventually_all.mpr
    intro i
    have p := power_positive_tests pd (by omega) kp cp pz tl tk (yp i) (regular i).1
    have m := power_positive_tests md (by omega) kp cm mz ul uk (yp i) (regular i).2
    have yes := strict i
    refine (p.1.mono (fun _ h => h.1)).and ((m.1.mono (fun _ h => h.1)).and ?_)
    by_cases flag : incoming i=true
    · simp only [flag,ite_true] at yes ⊢
      exact ((m.2.2.sub p.2.2).const_mul (sign i)).eventually_const_lt yes
    · simp only [flag] at yes ⊢
      exact ((p.2.1.sub m.2.1).const_mul (sign i)).eventually_const_lt yes
  · apply eventually_all.mpr
    intro i
    have p := power_negative_test pd hm cp pf tl tk (wp i)
    have m := power_negative_test md hm cm mf ul uk (wp i)
    exact ((p.sub m).const_mul (s i)).eventually_const_lt (negative i)

end ClassicalLienard

