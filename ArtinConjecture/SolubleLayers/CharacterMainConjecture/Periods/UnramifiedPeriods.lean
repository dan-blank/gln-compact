import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.BoundedHolomorphicFunctions
import ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.IwasawaFunctions
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.FamilyPoles
import ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp.UnramifiedPeriods₂
open Filter Topology PadicPeriodWeights
open PadicHodge (Qp Γ Ainf σA σD OE IntegersTensorAinf algClosureTensorMap coeffTensorMap)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} {χ ν : Γ p → (Qp p)ˣ} {π : Γ p → σ → ℤ_[p]}

local instance finQuot (n : ℕ) : Fintype (H ⧸ (PadicHodge.V.FiniteFieldFixingSubgroup p n).subgroupOf H) := .ofFinite _

end ArtinSoluble.P.DeRhamPeriods₂.HolExp.UnramifiedPeriods₂
