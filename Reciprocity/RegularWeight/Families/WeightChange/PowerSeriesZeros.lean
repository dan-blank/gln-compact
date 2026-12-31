import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PowerSeries

noncomputable section
namespace PeriodModule
namespace PowerSeriesFiniteZeros
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem content {ϖ : OE E} (h1 : ‖(ϖ : Ql p)‖ < 1)
    (h2 : ∀ o : OE E, ‖(o : Ql p)‖ < 1 → ϖ ∣ o) {F : PowerSeries (OE E)} (hF : F ≠ 0) :
    ∃ (m : ℕ) (G : PowerSeries (OE E)), F = C (ϖ ^ m) * G ∧ G.map (residue (OE E)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, coeff i F ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hF (PowerSeries.ext fun n => by simpa using hc n)
  have hai : ((coeff i F : OE E) : Ql p) ≠ 0 := fun h => hi (Subtype.ext h)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hai) h1
  have hex : ∃ m, ¬ ∀ j, ϖ ^ m ∣ coeff j F := ⟨M, fun h => by
    have := norm_of_dvd (h i)
    simp only [SubmonoidClass.coe_pow, norm_pow] at this
    linarith⟩
  have hpos : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (by rw [h]; intro j; simp)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hQ : ∀ j, ϖ ^ m ∣ coeff j F := by
    by_contra hc
    exact Nat.find_min hex (by omega : m < Nat.find hex) hc
  have hnQ : ¬ ∀ j, ϖ ^ (m + 1) ∣ coeff j F := by
    have := Nat.find_spec hex
    rwa [hm] at this
  choose g hg using hQ
  refine ⟨m, PowerSeries.mk g, PowerSeries.ext fun n => ?_, ?_⟩
  · rw [coeff_C_mul, coeff_mk]
    exact hg n
  · intro hz
    apply hnQ
    intro j
    have hj : residue (OE E) (g j) = 0 := by
      have := congrArg (coeff j) hz
      simpa using this
    rw [residue_eq_zero_iff, mem_lam] at hj
    obtain ⟨c, hc⟩ := h2 _ hj
    exact ⟨c, by rw [hg j, hc]; ring⟩

theorem alg_C (e : PowerSeries (OE E) →ₐ[OE E] OE E) (a : OE E) : e (C a) = a := by
  have := e.commutes a
  rwa [PowerSeries.algebraMap_eq] at this

theorem eval_coe (e : PowerSeries (OE E) →ₐ[OE E] OE E) (P : Polynomial (OE E)) :
    e (P : PowerSeries (OE E)) = P.eval (e X) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.coe_add, map_add, hf, hg, Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, map_mul, map_pow, alg_C]
    simp

theorem zeros_fin (fd : FiniteDimensional ℚ_[p] E) {F : PowerSeries (OE E)} (hF : F ≠ 0) :
    {o : OE E | ∃ e : PowerSeries (OE E) →ₐ[OE E] OE E, e X = o ∧ e F = 0}.Finite := by
  classical
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨m, G, rfl, hG⟩ := content h1 h2 hF
  have := complO' fd
  obtain ⟨P, U, H⟩ := PowerSeries.exists_isWeierstrassFactorization hG
  have hP : P ≠ 0 := H.isDistinguishedAt.monic.ne_zero
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro o ⟨e, rfl, he⟩
  rw [H.eq_mul, map_mul, map_mul, eval_coe, alg_C] at he
  have hU : e U ≠ 0 := (H.isUnit.map e).ne_zero
  have hw : ϖ ^ m ≠ 0 := pow_ne_zero _ fun h => h0 (by simp [h])
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  refine (Polynomial.mem_roots hP).2 ?_
  rcases mul_eq_zero.1 he with h | h
  · exact absurd h hw
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hU

end PowerSeriesFiniteZeros
end PeriodModule
end
end
