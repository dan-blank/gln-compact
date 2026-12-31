import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.BaseExtension

noncomputable section

namespace PadicSections.G
namespace GenBCConsA

open TensorProduct

theorem linearIndependent_pow_iff_transcendental {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    LinearIndependent R (fun i : ℕ => x ^ i) ↔ Transcendental R x := by
  rw [transcendental_iff_injective]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [Polynomial.aeval_eq_sum_range] at hp
    have hz := linearIndependent_iff'.1 h _ _ hp
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i ≤ p.natDegree
    · exact hz i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)
  · intro h
    have := (Polynomial.basisMonomials R).linearIndependent.map'
      (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 h)
    have e : (fun i : ℕ => x ^ i) = (Polynomial.aeval x).toLinearMap ∘ Polynomial.basisMonomials R := by
      funext i
      simp [Polynomial.coe_basisMonomials, Polynomial.aeval_monomial]
    rw [e]
    exact this

theorem transc_map {k Om L F : Type} [Field k] [Field Om] [Field L] [Algebra k L] [Field F]
    [Algebra Om F] [Algebra L F]
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    {x : L} (hx : Transcendental k x) : Transcendental Om (algebraMap L F x) := by
  rw [← linearIndependent_pow_iff_transcendental] at hx ⊢
  simpa [map_pow] using hli ℕ _ hx

end GenBCConsA
end PadicSections.G
