import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import AnabelianGeometry.Foundations.Statements.Sections.ConstantCurves

noncomputable section

namespace PadicSections
namespace G
namespace Cap

open B HR ConstantCurveSections GeometricGaloisSubgroup

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  (T : IntermediateField L A)

abbrev TowerAutomorphismGroup : Type := T ≃ₐ[L0] T

variable {L0 T}

def LiftsOnConstants (e : TowerAutomorphismGroup L0 T) (g : HE.GK K) : Prop :=
  ∀ c c' : kF (K := K) p, (c' : HE.Cl K) = g (c : HE.Cl K) →
    e (constantsToIntermediateField (K := K) (p := p) T c) = constantsToIntermediateField (K := K) (p := p) T c'

variable (L0 T)

end Cap
end G
end PadicSections
