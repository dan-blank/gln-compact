import Mathlib
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalDegreeCount
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveInvariantDivisors
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.PicardIsomorphism
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

section PtDefs

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def towerLayerFixedPlaces {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) : Set (@HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) :=
  {V | ∀ x y : towerLayerField H, σ (x : twT k L A l S) = (y : twT k L A l S) → (x ∈ V.1 ↔ y ∈ V.1)}

def ptOverS {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (V : @HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) : Prop :=
  ∃ U ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = U.1

def ptStab {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) : Prop :=
  ∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔ σ y ∈ IntermediateField.fixedField H

end PtDefs

section PtLeaves

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def ptFunAt : Prop :=
  ∀ S : Set (HPlace k L), twTowHyp k L A l S → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
    IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField H) ∧ ∃ g : ℕ, IsGenus k (towerLayerField H) g ∧ ∀ g' : ℤ, IsGenus k (towerLayerField H) g' → g' = g

end PtLeaves

section PtAll

def ptOne (P : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), Prop) : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), P k L A l

def LayerIsFunctionField : Prop := ptOne fun k L A _ _ _ _ _ l => ptFunAt (k := k) (L := L) (A := A) (l := l)
end PtAll

end G
end PadicSections

end
