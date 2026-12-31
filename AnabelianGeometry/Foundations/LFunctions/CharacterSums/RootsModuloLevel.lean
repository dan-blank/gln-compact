import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CharacterSumRootsModLevel

open KummerReductionSourceData AddL

variable {p : ℕ} [Fact p.Prime] (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (om : TeichmullerMapData k p)
def hv {F : Type} [Field F] : Option F → Fin 2 → F := fun t => t.elim ![1, 0] fun c => ![c, 1]
structure LinePointClassData (K₀ : Type) [Field K₀] where
  (l q M₀ ρ τ : ℕ)
  ξ : Fin τ → Option (HE.Cl K₀)
  S : Set (ValuationSubring K₀)
  g : Fin ρ → K₀
  s : Fin τ → Fin ρ → ∀ n : ℕ, ZMod (q ^ n - 1)
variable {K₀ : Type} [Field K₀] (W : LinePointClassData K₀)
end CharacterSumRootsModLevel
end G
end PadicSections
