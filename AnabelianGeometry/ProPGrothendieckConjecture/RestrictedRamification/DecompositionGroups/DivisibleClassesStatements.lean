import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Statement

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X]
abbrev PadicQuotientModule : Type := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])
variable {p}
variable (χ : G →* ℤ_[p]ˣ) (Z : Subgroup G)
variable (S : Set X) (U : OpenNormalSubgroup G)
end
end ProPGrothendieck.RestrictedRamification.B
