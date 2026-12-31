import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements
import AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsSepConstantExtension : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ f : ℕ, 0 < f →
    ∃ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
      Algebra.IsSeparable K K1 ∧
      ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
        B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f

def PlacesOverFinite₂ : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ M : Finset (B.HPlace ka K), ∃ M1 : Finset (B.HPlace ka1 K1), ∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v

def ExistsUniformizer : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∃ pi : B.HPlace ka K → Kˣ, ∀ V, B.IsUnif V (pi V : K)

end FunctionFieldLFunctionRoots
end G
end PadicSections
