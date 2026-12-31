import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O]
def RiemannRochFourierSum (ψ : AddChar ka O) (la : B.HDiv ka K → O) (E : B.HDiv ka K) (μ : Module.Dual ka (B.LSp E)) : O :=
  ∑ᶠ (s : B.LSp E) (_ : (s : K) ≠ 0), la (dvF ka (s : K) + E) * ψ (μ s)
def V1 (π : O) (ψ : AddChar ka O) (la : B.HDiv ka K → O) : Prop := ∃ c : ℕ, ∀ E μ, (Nat.card ka : O) ^ E.deg.toNat ∣ π ^ c * RiemannRochFourierSum ψ la E μ
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
