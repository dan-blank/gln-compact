import AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.WedgeKernel
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FibreClass
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix FrattiniFrame
section
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀]
def trW (D : FoxMatrixLiftData l g G G₀) (γ : G) (t : Tor l (T0 l g)) : Kb l := (D.a γ t).trace - D.v γ t - 1
def tau (D : FoxMatrixLiftData l g G G₀) (γ : G) (t : Tor l (T0 l g)) : Kb l := trW D γ t * trW D γ⁻¹ t
def Sim (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (t : Tor l (T0 l g)) : Prop := t ≠ 1 ∧ ∀ Φ : Module.End (Kb l) (DotProductKernelQuotient t →ₗ[Kb l] DotProductKernelQuotient t), Φ 1 = 0 → (∀ Z, LinearMap.trace (Kb l) (DotProductKernelQuotient t) (Φ Z) = 0) →
  Φ ∈ Submodule.span (Kb l) ((D.W t).linHom (D.W t) '' {γ : D.FoxRepresentationKernel | (γ : G) ∈ H})
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
end
end OuterAction₂
end G
end PadicSections
