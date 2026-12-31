import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.GaussSumNonzero

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticWeightCharSum

open Classical

variable {F : Type} [Field F] [Fintype F]

lemma psi_half {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) {ψ : F → AlgebraicClosure ℚ}
    (hψ : IsTraceAddChar p ψ) (u : F) : ψ ((u + u ^ p) / 2) = ψ u := by
  have := Fact.mk hp
  obtain ⟨h0, hadd, -, hpow⟩ := hψ
  have h2 : (2 : F) ≠ 0 := GaussSumProductNonzero.two_ne hp hp2
  have h2p : (2 : F) ^ p = 2 := by
    have := map_natCast (frobenius F p) 2
    rw [frobenius_def] at this
    exact_mod_cast this
  have e : (u + u ^ p) / 2 = u / 2 + (u / 2) ^ p := by
    rw [div_pow, h2p, add_div]
  have e2 : u / 2 + u / 2 = u := by
    rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ h2]
  rw [e, hadd, hpow, ← hadd, e2]

end QuadraticWeightCharSum
end G
end PadicSections
