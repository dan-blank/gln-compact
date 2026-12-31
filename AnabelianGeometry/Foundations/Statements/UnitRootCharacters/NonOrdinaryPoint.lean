import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.QuadraticMapFibres
import AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

open B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def IsPrimeToEllPart (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (X : Cv K) (t t' : HE.GK K → EllAdicAlgClosure l) : Prop := ∃ j : ℕ, ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n →
  (𝒪.valuation (t g) ≠ 1 → t' g = 0) ∧ (𝒪.valuation (t g) = 1 → (∃ m : ℕ, Nat.Coprime m (p * l) ∧ t' g ^ m = 1) ∧ 𝒪.valuation (t g ^ l ^ j - t' g ^ l ^ j) < 1)
def Kb (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := ∃ t', IsPrimeToEllPart p l 𝒪 X t t' ∧ IsUnitRootKummerElement p l 𝒪 r₀ X a t' α
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
