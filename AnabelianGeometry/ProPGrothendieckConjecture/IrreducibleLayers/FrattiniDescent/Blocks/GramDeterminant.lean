import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Module Submodule PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {V A R S : Type} [Group V] [TopologicalSpace V] [CommRing A] [TopologicalSpace A] [CommRing R] [CommRing S] {ι : A →+* R} {ψ : V →* A}
theorem powerSeries_coeff_one_mul₃ (a b : R⟦X⟧) : coeff 1 (a * b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]
end
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (u : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) (f2 : ∀ w, mu MvPowerSeries.X w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include u f1
end ProPGrothendieck.IR
