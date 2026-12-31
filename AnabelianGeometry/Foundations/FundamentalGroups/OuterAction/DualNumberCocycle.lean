import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonScalarCorner
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.LevelCoefficients
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Slices
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.CompletedAlgebra
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.WeightsLieAlgebra
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonInnerCorner
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix FrattiniFrame
section
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀]
def Z2 {F : Type} [Group F] [TopologicalSpace F] (ab : F → T0 l g) (t : Tor l (T0 l g)) (e : T0 l g →+ ℤ_[l]) (z₀ z₁ : F → Kb l) : Prop :=
  z₀ ∈ TwistedContinuousCocycles₂ ab t ∧ Continuous z₁ ∧ ∀ a b, z₁ (a * b) = z₁ a + t.1 (ab a) * (z₁ b + algebraMap ℤ_[l] (Kb l) (e (ab a)) * z₀ b)
end
end OuterAction₂
end G
end PadicSections
