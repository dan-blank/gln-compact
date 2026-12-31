import GaussianModel.AllRanks.ModeratePlaces.Main
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.AllRanks.VarietyProperties.FarPlaceLattice
import GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section

namespace Grand.Place
open GaussianFoundations Maass Filter Topology MeasureTheory Toric Finset FarHeightComposite
open Lower (cube)
open Chow (of)
open Limit.Build (HasOrder maj)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

variable [NeZero n] {𝓖 : Setting L n}

variable (𝓖) in
theorem _root_.Grand.Setting.isPositive : ∀ᶠ s in atTop, Export.IsPositive (numbers 𝓖) s := Export.isPositive (seesChains (Value.hasChains 𝓖))

variable (two : 2 ≤ frank n)
include two

variable (𝓖)

end Grand.Place
