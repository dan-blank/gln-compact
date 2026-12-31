import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [Fact p.Prime]

def axApproximationFiniteExtension : Prop :=
  AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p → AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p →
    ∀ F : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) F →
      ∀ (o : ℂ_[p]) (ε : ℝ), 0 < ε →
        (∀ σ : padicInertiaSubgroup p, (∀ y ∈ F, σ • y = y) → ‖σ • o - o‖ ≤ ε) →
        ∃ x ∈ F, ‖o - x‖ ≤ (p : ℝ) ^ 2 * ε

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation
