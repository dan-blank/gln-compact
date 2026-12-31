import AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters
import AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDigitSymbols

namespace PadicSections
namespace MagnusFiltration

open Classical

noncomputable def padicIntRepresentative (p N : ℕ) [Fact p.Prime] (z : ℤ_[p]) : ℤ :=
  ((PadicInt.toZModPow N z).val : ℤ)

noncomputable def adaptedSymplecticElement (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : FreeAlgebra ℤ (SL g) :=
  FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
    FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) +
  ∑ a : SL g, ∑ b : SL g, (if a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩ then 0 else
    padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
      κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))) •
    (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b)

noncomputable def wordCombToFreeAlgebra {X : Type} (s : IntWordComb X) : FreeAlgebra ℤ X :=
  s.sum fun l c => c • freeAlgebraWord l

end MagnusFiltration
end PadicSections
