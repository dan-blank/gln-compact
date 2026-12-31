import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import AutomorphicForms.GeneralLinear.Assembly.Statement.NumberFields

open Filter

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {K : Type} [Field K] [NumberField K]
  (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z.carrier)
def InfinitePlacesLabelled : Prop := ∃ b : Z.carrier ⧸ Λ.group ≃ (K →+* ℂ), ∀ (d : ℕ) (ρ : Param Λ.group d) α l, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → HasIsobaricInfinitesimalCharacter₂ α l →
  ∀ (g : Z.carrier) (ζ : ℂ) (x : Λ.group), x.val = g⁻¹ * ι (FiniteCoverTheory.toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (l (b g)).map (ex · ζ)
def WeightsMatch : Prop := ∀ (α : Sys K) (d a : ℕ), (∃ ρ : Param Λ.group d, FiniteCoverTheory.Statement.HasWeight ι ρ a ∧ FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α) ↔
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ Y.rank = d ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ OfWeight a l
end

end GeneralLinearForms.Link
