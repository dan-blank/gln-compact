import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.GeometricKernel
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.RationalFunctionField
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.Collineations
import AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

namespace PadicSections
namespace G
namespace TrivialZeroRoots

open B HR AffineCurveCorrespondences EulerProductAndPowerSums FunctionFieldLFunctionRoots Polynomial Classical

def IsArchimedeanValuation {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) : Prop := ∀ x y : Ω, 𝒪.valuation x < 1 → y ≠ 0 → ∃ n : ℕ, 𝒪.valuation (x ^ n) < 𝒪.valuation y
def un {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (A : Multiset Ω) : ℕ := (A.filter fun x => 𝒪.valuation x = 1).card
def ForAllAlgClosedCharP (P : ∀ (p l : ℕ) (k : Type) [Field k], Prop) : Prop := ∀ (p l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l.Prime → p ≠ l → PadicSections.V.IsAlgebraicOverFiniteField k → P p l k
def Kb : Prop := ForAllAlgClosedCharP fun p l k _ => ∀ (a : ℕ) (ι : Type) [Fintype ι] (η c : ι → k), 1 ≤ a → l ∣ p ^ a - 1 → (l = 2 → 4 ∣ p ^ a - 1) → (∀ i, c i ^ p ^ a = c i ∧ ∃ e, η i ^ l ^ e = 1) →
  ∑ i, c i * η i = 0 → ∑ i ∈ Finset.univ.filter (fun i => η i ^ p ^ a = η i), c i * η i = 0
def Fld : Prop := ForAllAlgClosedCharP fun _ l k _ => ∀ S : Set k, 0 ∈ S → (∃ z ∈ S, z ≠ 0 ∧ z ≠ 1) → (∀ x ∈ S, 1 - x ∈ S ∧ ∀ y ∈ S, x * y ∈ S) →
  (∀ (b : ℕ) (r : k), 1 ≤ b → ∀ z ∈ S, ∀ z' ∈ S, z ≠ 0 → z ≠ 1 → (1 + z * (r - 1)) ^ l ^ b - 1 = z' * (r ^ l ^ b - 1) → r ^ l ^ b ∈ S) → S = Set.univ
end TrivialZeroRoots
end G
end PadicSections
