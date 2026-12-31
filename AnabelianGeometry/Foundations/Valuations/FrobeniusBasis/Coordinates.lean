import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.FrobeniusSpace
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace PowerBasisCoordinates

open FrobeniusVectorSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def FrobeniusPowerBasisMap (p : ℕ) [Fact p.Prime] [CharP K p] (t : K) : (Fin p → K) →ₗ[K] FrV K p :=
  lin (p := p) (fun i : Fin p => t ^ (i : ℕ))

variable {t : K}

variable (hb : Function.Bijective (FrobeniusPowerBasisMap p t))

variable [NeZero p]

end PowerBasisCoordinates
end G
end PadicSections
