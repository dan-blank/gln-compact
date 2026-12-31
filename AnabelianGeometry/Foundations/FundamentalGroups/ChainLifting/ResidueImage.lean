import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.DistinctResidues
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace ResidueEmbeddingOfPlace

open GenusZeroSpecialisation HR MoebiusChainField SpecialisationDatum SpecialisationGaussData RootLiftingAlongResidue MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def J (P : Pre l a u) (x : P.w) : AlgebraicClosure (RatFunc (ClosureResidueField u)) := P.j (IsLocalRing.residue P.w x)

theorem memW (P : Pre l a u) (f : Polynomial (HE.Cl K)) (hf : ∀ m, f.coeff m ∈ u) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap _ _ f) ∈ P.w := by
  have h1 : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) f ∈ P.Ot := (P.gauss f).2 hf
  rw [← P.wOver] at h1
  exact h1

end ResidueEmbeddingOfPlace
end G
end PadicSections
