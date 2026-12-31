import Functoriality.SmallRank.AutomorphicForms.MaassForms.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem IsRat.int (h : IsRat F) (a : 𝓞 F) : ∃ n : ℤ, a = n := by
  obtain ⟨q, hq⟩ := h a
  have h1 : IsIntegral ℤ (algebraMap ℚ F q) := hq ▸ a.isIntegral_coe
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (isIntegral_algebraMap_iff.1 h1)
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [← hq, ← hn]; simp
theorem IsRat.int_of (h : IsRat F) (x : F) (hx : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ n : ℤ, x = n := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    have := (mem_int_iff _).2 (hx v)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  obtain ⟨n, rfl⟩ := h.int a
  exact ⟨n, by simp⟩
theorem IsRat.dvd_of (h : IsRat F) (n : ℤ) (N : ℕ) (hN : N ≠ 0)
    (hn : ∀ v : Pl F, ‖(n : Fv F v)‖ ≤ ‖(N : Fv F v)‖) : (N : ℤ) ∣ n := by
  obtain ⟨k, hk⟩ := h.int_of ((n : F) / N) fun v => by
    rw [map_div₀, map_intCast, map_natCast, norm_div]
    exact div_le_one_of_le₀ (hn v) (norm_nonneg _)
  refine ⟨k, Int.cast_injective (α := F) ?_⟩
  have : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast; rw [← hk]; field_simp
def IsRat.e (h : IsRat F) : ℤ ≃+* 𝓞 F := RingEquiv.ofBijective (Int.castRingHom _)
  ⟨Int.cast_injective, fun a => let ⟨n, hn⟩ := h.int a; ⟨n, hn.symm⟩⟩
theorem norm_nat_lt (v : Pl F) (N : ℕ) : ‖(N : Fv F v)‖ < 1 ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [← norm_toCompletion_lt_one_iff₂]; simp
theorem norm_nat_le (v : Pl F) (N : ℕ) : ‖(N : Fv F v)‖ ≤ 1 := by
  simpa using norm_toCompletion_integer_le_one (v := v) (N : 𝓞 F)
theorem IsRat.place (h : IsRat F) (p : ℕ) (hp : p.Prime) : ∃ v v₀ : Pl F, v ≠ v₀ ∧
    ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ ∧ (∀ w : Pl F, w ≠ v → ‖(p : Fv F w)‖ = 1) ∧
    ∀ N : ℕ, ¬ p ∣ N → ‖(N : Fv F v)‖ = 1 := by
  have hP : Prime (p : 𝓞 F) := by
    have := (MulEquiv.prime_iff h.e.toMulEquiv (p := (p : ℤ))).2 (Nat.prime_iff_prime_int.1 hp)
    simpa using this
  let v : Pl F := ⟨Ideal.span {(p : 𝓞 F)}, (Ideal.span_singleton_prime hP.ne_zero).2 hP,
    by simpa using hP.ne_zero⟩
  have hq : qv v = p := by
    have h1 : Module.finrank ℤ (𝓞 F) = 1 := by
      rw [← (h.e.toAddEquiv.toIntLinearEquiv).finrank_eq]; simp
    have h2 : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    simp only [qv, v, Ideal.absNorm_span_singleton]
    rw [h2, Algebra.norm_algebraMap, h1]; simp
  have := infPl (F := F)
  obtain ⟨v₀, h0⟩ := exists_ne v
  refine ⟨v, v₀, h0.symm, ?_, fun w hw => ?_, fun N hN => ?_⟩
  · have h1 := HeightOneSpectrum.intValuation_singleton v hP.ne_zero rfl
    have h2 : Valued.v (p : Fv F v) = WithZero.exp (-1 : ℤ) := by
      rw [← h1, ← HeightOneSpectrum.valuation_of_algebraMap (K := F),
        ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      congr 1
      exact (map_natCast ((toV v).comp (algebraMap (𝓞 F) F)) p).symm
    rw [norm_of_val v h2, hq]; simp
  · refine (norm_nat_le w p).antisymm (not_lt.1 fun hl => hw ?_)
    rw [norm_nat_lt] at hl
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hl)).symm
  · refine (norm_nat_le v N).antisymm (not_lt.1 fun hl => hN ?_)
    rw [norm_nat_lt, Ideal.mem_span_singleton] at hl
    have : h.e (p : ℤ) ∣ h.e (N : ℤ) := by simpa using hl
    exact Int.natCast_dvd_natCast.1 ((map_dvd_iff h.e).1 this)
theorem stArith : StArith :=
  ⟨(IntermediateField.botEquiv ℚ SymmetricPowerDeduction.Om).symm.surjective,
    fun _ _ _ h => ⟨h.int_of, h.dvd_of, h.place⟩⟩
end MaassForm
end
end
